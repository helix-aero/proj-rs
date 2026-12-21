# Le dos GPU (`feature = "gpu"`, `Proj::convert_array_gpu`)

Ce lot ne porte pas de code PROJ : il ajoute un second chemin de calcul pour les tranches, sur le GPU
(`wgpu` : Vulkan, Metal, DX12). PROJ n'a pas d'équivalent. Les valeurs de référence des tests sont
celles de PROJ 9.9.0 (`cs2cs` compilé par `tools/build-reference.sh`), et le chemin CPU de la crate,
déjà vérifié contre PROJ, sert de référence aux grilles de points.

La feature est **éteinte par défaut** : sans elle, `wgpu`, `pollster` et `bytemuck` ne sont pas dans
l'arbre de dépendances et aucune ligne de ce lot n'est compilée.

## Ce que fait l'API

```rust
let gpu = GpuContext::new()?;                      // adaptateur, périphérique, shader compilé
let proj = Proj::new_known_crs("EPSG:4326", "EPSG:32631", None)?;
let (_, rapport) = proj.convert_array_gpu(&mut points, &gpu)?;
```

`convert_array_gpu` rend le résultat de `convert_array`. Si **tous** les pas de la transformation ont
un noyau GPU, la tranche passe par le GPU, par blocs ; sinon elle passe par le chemin CPU, et le
`GpuReport` dit combien de points sont allés où et pourquoi (`Fallback`). Un appel ne rate jamais
faute de noyau. Les points d'un bloc que le GPU ne tranche pas (voir plus bas) font repasser **ce
bloc** par le CPU, qui rend sa réponse et son erreur.

## Un interpréteur, pas un shader par transformation

Écrire un shader par transformation obligerait à réécrire chaque projection. À la place :

- une transformation devient une **liste d'opérations** (`GpuProgram`), chacune agissant sur la paire
  (a, b) : échange d'axes et mise à l'échelle (`Affine`), préparation et finalisation de `Classic`
  (`PrepFwd`, `FinishFwd`, `PrepInv`, `FinishInv`), et un noyau (`MercFwd`, `TmercFwd`, `LccInv`...) ;
- un seul shader, l'**interpréteur** (`src/gpu/wgsl/interpreter.wgsl`), lit cette liste dans un buffer
  et l'exécute, un thread par point. Il est compilé une fois par `GpuContext` ;
- chaque `Step` se décrit lui-même avec `Step::lower_gpu` (`engine.rs`), et `Pipeline` assemble les
  siens depuis son plan (`plan::lower_gpu`), les suites d'échanges d'axes et de conversions d'unités
  déjà repliées en une seule opération `Affine`. Un pas sans noyau rend `false` : le tout reste sur le
  CPU.

Ajouter une projection au GPU, c'est donc : un `Opcode` (`program.rs`), sa fonction dans
`interpreter.wgsl`, un `gpu_op` sur le noyau et `Kernel::gpu_kernel`. Le reste (blocs, repli, rapport,
façade, axes de la façade ISO) est déjà là.

## Noyaux couverts

| noyau | sens | étape CPU |
|---|---|---|
| Transverse Mercator exact (Poder/Engsager, ordre 6) : `utm`, `tmerc`, `etmerc` | les deux | `Classic<Tmerc>` |
| Lambert conforme conique, ellipsoïdal ou sphérique, `n` de l'un ou l'autre signe | les deux | `Classic<Lcc>` |
| Mercator sphérique : `webmerc`, `merc` sans excentricité | les deux | `Classic<WebMerc>`, `Classic<Mercator>` |
| échanges d'axes et conversions d'unités | les deux | `Affine` du plan |

Toute paire du catalogue ISO qui n'est faite que de ces pas passe par le GPU : `EPSG:4326` vers
`EPSG:32631`, `2154`, `3857` et leurs inverses, `2154` vers `32631` (deux projections dans un seul
programme). Restent au CPU, par construction : les grilles, les changements de datum
(`cart`, `helmert`), les paires dont l'opération est choisie point par point (`Route::Alternatives`),
`+approx`, `+over`, `+geoc`, un pipeline avec `push` et `pop` (l'état est par point), Mercator
ellipsoïdal (son inverse itère), et toutes les autres projections.

## Précision

- **`f64`** quand le périphérique a `SHADER_F64` : Vulkan sur NVIDIA et AMD. Les tampons sont en `f64`.
- **Double-float** sinon (Metal, DX12, Intel, mobile) : un nombre est la somme de deux `f32`, environ
  48 bits de mantisse. Tout le calcul passe par les mêmes appels (`ad`, `sb`, `ml`, `dv`, `sq`) que
  le chemin `f64`, donc le même algorithme.

`sin`, `cos`, `atan2`, `exp` et `log` n'existent pas en `f64` dans les shaders. Naga accepte
`sin(x)` sur un `f64`, puis le pilote renvoie du faux sans erreur (lavapipe : `sin(2.0lf)` vaut 0).
Elles sont réécrites en WGSL (`interpreter.wgsl`, polynômes générés par `shader.rs`) : `sin` et `cos`
par réduction de Cody-Waite et série, `exp` par réduction par `ln 2` et série, `log` et `atan2` par
une estimation en `f32` du matériel suivie d'une correction à pleine précision (Halley, rotation
exacte), `asinh`, `sinh` et `atanh` par `exp` et `log`.

**Fast-math.** Un pilote qui réassocie replie `(a+b)-a` en `b` et détruit les termes d'erreur du
double-float. Mesa (lavapipe) le fait, Metal le fait par défaut, et `wgpu` 30 n'a aucun réglage pour
l'éviter. Le premier jet de ce lot contournait Metal par un shader MSL en « passthrough », une API
`unsafe` de `wgpu` : la règle du dépôt l'interdit, il n'en reste rien. Le shader est le même WGSL
partout, et il tient en fast-math par trois moyens :

1. `bar` (`prelude_df.wgsl`) : un `bitcast` suivi d'un ET avec un masque lu à l'exécution rend une
   valeur opaque au compilateur. **Chaque** résultat intermédiaire des transformations sans erreur
   (`two_sum`, `quick_two_sum`, `split`, le produit de Dekker) passe par elle, pas seulement la
   somme : avec la seule somme protégée, Metal annule encore `s - (s - a)`.
2. Le logarithme ne part plus du `log` du pilote : en fast-math celui de Metal ne tient que quelques
   millièmes, et une correction de Halley n'en tire alors que 1e-8 (2 cm en Mercator, mesuré).
   `log_estimate` (`interpreter.wgsl`) sort l'exposant par les bits et calcule
   `2 atanh((m - 1) / (m + 1))` en `f32`, à 2e-7 près sur tout pilote.
3. Au démarrage, `GpuContext` fait tourner un contrôle (`canary`) : `two_sum(1, 2^-30)` doit rendre
   `(1, 2^-30)` et `two_prod(1+2^-12, 1+2^-12)` doit rendre `(1+2^-11, 2^-24)`. S'il échoue, le
   double-float est refusé sur ce périphérique (`GpuError::Unusable`) et, quand `f64` manque aussi,
   aucun contexte n'est rendu : l'appelant reste sur le CPU.

**Le produit exact.** WGSL ne garantit pas que `fma` soit fusionnée. Le contrôle est donc lancé
d'abord avec `two_prod` écrit par `fma` (une opération) : s'il passe, le pilote fusionne et
l'interpréteur est compilé ainsi ; sinon il est relancé avec Veltkamp-Dekker (dix-sept opérations),
exact partout. Sur un Apple M1 Max `fma` passe, et le calcul seul y gagne 25 à 35 %.

**Ce que le double-float ne tient pas : Mercator près du pôle.** Une latitude en double-float est
connue à 48 bits, soit 5e-15 rad, et Mercator multiplie cela par `R / cos φ` : 4e-7 m à 85°, bien
plus au-delà. Mesuré : 0,94 µm au pire à 85°, tout juste sous la règle de parité. Au-delà de 85,1° le
noyau Mercator du double-float lève le drapeau et le CPU répond ; en `f64` seul le pôle lui-même
est écarté. La réduction d'argument de `sin` et `cos` soustrait `π/2` en trois morceaux `f32` (72
bits) pour que cette constante n'ajoute pas sa propre erreur à celle de l'entrée.

## Points que le GPU ne tranche pas

Le noyau lève un drapeau par bloc (un `atomicOr` sur un mot) ; le bloc entier repasse alors par le
chemin CPU, qui décide. Ce sont : une valeur non finie ou NaN, une latitude au-delà du pôle (le CPU
écrête ou refuse selon `EPS_LAT`), une longitude à plus de 10 radians, un point hors du domaine du
noyau (`ce` de Transverse Mercator au-delà de `CE_LIMIT`, pôle de Lambert, `|φ|` au-delà de 85,1°
en Mercator double-float et à 1e-9 du pôle en Mercator `f64`), `rho` nul au Lambert inverse, un `tau` de Newton à plus de `2/√ε`. La liste est
volontairement plus large que celle du CPU : un faux positif coûte un bloc au CPU, un faux négatif
serait un résultat faux.

Le contrat de `convert_array` est gardé : une erreur est celle que le CPU donne pour le premier point
fautif, les blocs avant lui sont convertis et celui qui échoue garde son entrée, une valeur qui ne
tient pas dans le type de la tranche (`f32`) est signalée à la fin.

## Mesures

### Parité

Écart contre PROJ 9.9.0 (`cs2cs`, 5 points par paire) : au plus 9,5e-8 m en double-float et 3,7e-9 m
en `f64` ; 4e-13 degré au plus au retour (lavapipe). Écart contre le chemin CPU sur 200 000 points
par conversion (monde entier en Web Mercator, zone entière en UTM, France entière en Lambert) :

| | double-float, Apple M1 Max (Metal) | double-float, lavapipe | `f64`, lavapipe |
|---|---:|---:|---:|
| aller, mètres, au plus | 6,2e-7 (Mercator à 85°), 1,2e-7 pour les autres | 9,4e-7, 1,5e-7 | 4,7e-9 |
| retour, degrés, au plus | 2,4e-12 | 2,0e-12 | 6,8e-14 |

La règle de parité du dépôt (1 µm, 1e-11 degré, `docs/PARITY.md`) tient dans les trois cas, sans
tolérance propre au GPU. Les colonnes lavapipe datent du premier jet (`log` du pilote, barrière sur la
seule somme) : elles n'ont pas été refaites avec le shader actuel, faute de lavapipe sur la machine de
mesure. Le `f64` n'a été mesuré sur aucun vrai GPU.

### Vitesse, Apple M1 Max (Metal, double-float, 10 cœurs)

`proj-rs-gpu-bench`, blocs de 524 288 points, 4 fils. Appel entier, en ns par point, et ce que le
GPU vaut contre le CPU (au-dessus de 1 il gagne) :

| conversion | points | calcul seul | appel entier | contre 1 cœur | contre 10 cœurs |
|---|---:|---:|---:|---:|---:|
| 4326 vers 3857 | 100 000 | 2,04 | 7,41 | 2,8 | 0,48 |
| 4326 vers 3857 | 1 000 000 | 0,93 | 3,32 | 6,3 | 1,06 |
| 4326 vers 3857 | 4 000 000 | 0,88 | 2,18 | 9,5 | 1,62 |
| 4326 vers 32631 | 100 000 | 3,43 | 9,34 | 3,3 | 0,60 |
| 4326 vers 32631 | 1 000 000 | 2,83 | 5,43 | 5,7 | 1,03 |
| 4326 vers 32631 | 4 000 000 | 2,82 | 3,60 | 8,6 | 1,56 |
| 32631 vers 4326 | 4 000 000 | 3,23 | 4,24 | 8,2 | 1,45 |
| 4326 vers 2154 | 4 000 000 | 2,04 | 3,26 | 10,4 | 1,79 |
| 2154 vers 4326 | 4 000 000 | 7,86 | 9,38 | 6,5 | 1,24 |

Le premier jet, sur la même machine et le même banc, donnait 11,2 ns par point pour 4326 vers 3857
à 1 000 000 de points (calcul seul 1,05) et 12,8 pour 4326 vers 32631 (calcul seul 3,02) : neuf
dixièmes de l'appel étaient des copies. Ce qui a changé est décrit dans « Le chemin d'un bloc ».

Coût fixe. Un contexte : 19 ms à la première création dans un processus (cache de shaders de Metal
chaud ; 240 ms juste après un changement du shader), 4,5 ms pour les suivantes ;
`GpuContext::shared` ne le paie qu'une fois par processus. Un appel : 0,4 ms au moins, même pour
mille points, c'est l'aller-retour d'un tampon de commandes Metal. Un cœur fait dix mille points UTM
dans ce temps, d'où `min_points` à 65 536.

Aucune mesure sur un GPU à mémoire séparée (NVIDIA, AMD) ni sur un GPU intégré Intel.

## Le chemin d'un bloc

Le calcul ne fait qu'un dixième à un tiers d'un appel ; le reste est le trajet des points. Il est
réduit ainsi :

- **Une écriture, une lecture.** Les fils du contexte (`GpuOptions::threads`, quatre au plus par
  défaut) écrivent le bloc au format du périphérique dans un tampon de l'hôte, qui part en une copie.
  Au retour ils lisent la mémoire mappée et écrivent directement dans la tranche de l'appelant. Le
  premier jet copiait le bloc quatre fois à l'aller et deux fois au retour, sur un fil. La copie de
  l'hôte reste : une vue `WriteOnly` de `wgpu` sur une tranche n'est pas `Send`, donc les fils ne
  peuvent pas écrire dans la mémoire du périphérique.
- **`Transfer::Mapped`** quand le GPU partage la mémoire du CPU (GPU intégré, Apple silicon) et que
  l'adaptateur a `MAPPABLE_PRIMARY_BUFFERS` : le shader lit et écrit les tampons que le CPU mappe,
  sans tampon de transit ni copie sur le périphérique. Mesuré à 16 000 000 de points : 2,10 ns par
  point contre 3,90 en `Transfer::Staged` (4326 vers 3857), 3,40 contre 4,44 (4326 vers 32631).
  `Staged` (tampon de transit dans chaque sens, comme WebGPU) est pris ailleurs ;
  `GpuOptions::with_transfer` force l'un ou l'autre.
- **Deux blocs en vol** (`IN_FLIGHT`) : le bloc suivant est écrit pendant que le périphérique calcule
  celui-ci. Les blocs sont rendus dans l'ordre, donc le contrat d'erreur ne change pas.
- **Des tampons gardés.** Le contexte garde les tampons d'un appel pour le suivant (deux jeux au
  plus, les plus grands). Un appel qui reprend la transformation et le nombre de points du précédent
  n'envoie ni constantes, ni programme, ni en-tête ; le mot de drapeau est remis à zéro par une copie
  dans le tampon de commandes, pas par un envoi.
- **Un interpréteur, compilé une fois.** Changer de transformation n'est qu'un envoi de quelques
  centaines d'octets : aucun shader n'est compilé après la création du contexte.

## Le banc

`cargo run --release --features gpu --bin proj-rs-gpu-bench` (`--quick`, `--big` jusqu'à 16 millions
de points, `--sizes a,b,c`) écrit du Markdown sur stdout. Pour chacune des six conversions (Web
Mercator, UTM 31N, Lambert-93, dans les deux sens) et chaque précision que le périphérique offre :

- l'écart au chemin CPU sur 200 000 points, avec le verdict contre la règle de parité ;
- le calcul seul (données déjà sur le périphérique, `Proj::gpu_dispatch_seconds`, caché), en ns par
  point et en Mpts/s ;
- l'appel entier (`convert_array_gpu` : conversion au format du périphérique, envoi, calcul,
  lecture), en ns par point, et le rapport au CPU **sur un cœur** et **sur tous les cœurs**
  (`project_array`, un `Proj` par thread créé avant l'horloge) : au-dessus de 1 le GPU gagne.

Un adaptateur logiciel (llvmpipe, WARP, SwiftShader) est signalé en tête : ses temps ne disent rien
d'un GPU. Le banc `proj-rs-bench --features gpu` garde ses quatre cas `gpu_convert_array_*` pour
l'historique (`bench/history.jsonl`) ; le banc GPU, lui, produit un rapport, pas une ligne d'historique.

## Mémoire

Par jeu de tampons, pour des blocs de `n` points : `16 n` octets d'entrée et `16 n` de sortie sur le
périphérique (plus `16 n` de lecture en `Transfer::Staged`), et `16 n` sur l'hôte pour le bloc au
format du périphérique. Un appel de plus d'un bloc tient deux jeux. Défaut : 524 288 points par
bloc, soit 48 Mio en `Mapped` et 64 Mio en `Staged`, bornés par les limites du périphérique. Un
appel plus court que le bloc ne prend que sa taille (4 Mio pour 100 000 points).

**Ces tampons restent au contexte après l'appel**, c'est le prix d'un appel suivant sans
allocation. `GpuContext::held_bytes` dit combien, `GpuContext::release_buffers` les rend. Des blocs
de 1 048 576 points gagnent 0 à 0,5 ns par point à 16 000 000 de points et coûtent 96 Mio ; des
blocs de 131 072 points tiennent dans 12 Mio et coûtent 1,3 à 2 ns par point.

## Écarts et limites

- **Pas bit à bit.** Le GPU a ses propres `sin` et `log` : l'écart au CPU est de l'ordre de 1e-7 m en
  double-float, pas zéro. `convert_array_gpu` le dit dans sa documentation.
- **`f64` en WGSL.** La documentation de `Features::SHADER_F64` parle de SPIR-V. Le type `f64` est
  accepté par le front WGSL de naga 31 (`enable wgpu_f64;`) et fonctionne sur lavapipe ; Metal et DX12 n'ont pas la
  feature et passent par le double-float. Un changement de naga peut le casser : les tests le
  verraient.
- **Un seuil, `min_points`.** Sous 65 536 points un appel reste au CPU. Mesuré sur un Apple M1 Max
  seulement ; un GPU à mémoire séparée a un autre plancher : à régler avec `proj-rs-gpu-bench`.
- **Des fils dans l'appel.** L'écriture et la lecture d'un bloc de plus de 65 536 points lancent
  jusqu'à `threads` fils (`std::thread::scope`), d'où `C: Send + Sync` sur `convert_array_gpu`.
  `with_threads(1)` garde l'appel sur son fil.
- **Un point signalé coûte son bloc.** Un bloc signalé repasse en entier par le CPU : un seul point hors domaine coûte 524 288 points au CPU avec les blocs par défaut.
- **MSRV.** `wgpu` 30 demande Rust 1.87 ; la crate est à 1.89.
- **Les machines sans GPU** (la CI Linux) n'exécutent pas les tests d'intégration : ils rendent la
  main sans adaptateur. `PROJ_GPU_REQUIRED=1` en fait un échec. Les tests de lowering
  (`src/gpu/array.rs`) tournent partout. Sur Windows et macOS la CI peut trouver un adaptateur
  logiciel (WARP, Metal) et alors exécuter tout.

## Correspondance des tests

| test | ce qu'il garde |
|---|---|
| `tests/gpu_parity.rs::proj_values_*` | les valeurs de PROJ 9.9.0, dans les deux précisions |
| `web_mercator_over_the_world`, `utm_*`, `lambert93_over_france`, `two_projections_in_one_pipeline` | le GPU contre le CPU, aller et retour, sur des milliers de points, plusieurs blocs |
| `native_proj_strings_in_radians` | `Proj::new` : `utm`, `tmerc`, deux `lcc` (`n` de chaque signe, sphère), `webmerc`, `merc` sphérique |
| `a_transform_without_a_kernel_runs_on_the_cpu`, `projections_without_a_kernel_are_unsupported` | le repli, et son résultat identique au CPU bit à bit |
| `a_small_call_stays_on_the_cpu` | le seuil |
| `mercator_near_the_pole_stays_within_the_rule` | Mercator au-delà de 85° : le double-float passe au CPU, le `f64` reste sur le GPU, la règle tient |
| `a_block_with_a_point_the_gpu_does_not_decide_goes_to_the_cpu`, `an_error_is_the_cpu_error`, `a_longitude_wraps_as_on_the_cpu` | les points hors décision et les erreurs |
| `single_precision_slices` | une tranche `f32` |
| `both_transfers_give_the_same_points` | `Mapped` et `Staged` rendent les mêmes bits |
| `the_threads_do_not_change_a_point` | un fil ou quatre, un bloc coupé entre fils, un dernier bloc incomplet |
| `the_buffers_of_a_call_serve_the_next_one` | les tampons gardés, un autre programme dans les mêmes, `release_buffers` |
| `the_shared_context_is_made_once` | `GpuContext::shared` |
| `src/gpu/array.rs::tests`, `src/gpu/program.rs::tests` | ce que chaque transformation devient, sans périphérique |

## Commandes

```bash
cargo test --features gpu --test gpu_parity        # un adaptateur, ou lavapipe
VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json cargo test --features gpu --test gpu_parity
cargo clippy --workspace --all-targets --all-features -- -D warnings
cargo run --release --features gpu --bin proj-rs-bench        # cas gpu_convert_array_*
cargo run --release --features gpu --bin proj-rs-gpu-bench    # le banc GPU, en Markdown
```
