import ProjProofs.LemmasC
import ProjProofs.Reals
import ProjModel.Gen.gpu.shader.s01

/-! # The text of the shader: constants, polynomials, parts -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ProjModel.W1Shader

open Gen.gpu.program Gen.gpu.device Gen.gpu.shader

variable {α : Type} [Num α]

/-- By definition: a constant is one 64-bit literal, or the two 32-bit parts of `split`; a part alone is a 64-bit literal, or a pair whose second is zero. -/
theorem w1_konst (x : α) :
    konst .Float64 x = "(" ++ Gen.outside.exponent_form x ++ "lf)" ∧
      konst .DoubleFloat x = "DF(" ++ Gen.outside.exponent_form (split x).1 ++ ", " ++ Gen.outside.exponent_form (split x).2 ++ ")" ∧
      konst_part .Float64 x = "(" ++ Gen.outside.exponent_form x ++ "lf)" ∧
      konst_part .DoubleFloat x = "DF(" ++ Gen.outside.exponent_form x ++ ", 0.0)" :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A loop that only adds text. -/
theorem texts {β : Type} (l : List β) (f : β → String) (s : String) (body : β → String → Id (ForInStep String)) (h : ∀ x s, body x s = .yield (s ++ f x)) :
    Id.run (forIn l s body) = s ++ String.join (l.map f) := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons, h]
    refine (ih (s ++ f a)).trans ?_
    simp [String.append_assoc]

/-- A loop that only adds text, and what comes after it. -/
theorem then_texts {β γ : Type} (l : List β) (f : β → String) (s : String) (body : β → String → Id (ForInStep String)) (k : String → Id γ) (r : γ)
    (h : ∀ x s, body x s = .yield (s ++ f x)) (hk : Id.run (k (s ++ String.join (l.map f))) = r) : Id.run (forIn l s body >>= k) = r := by
  rw [← hk, ← texts l f s body h]
  rfl

/-- The first line of a polynomial. -/
def first (precision : Precision) (name : String) (c : α) : String := "    var " ++ name ++ " = " ++ konst precision c ++ ";\n"

/-- The line that multiplies by the variable and adds a coefficient. -/
def next (precision : Precision) (name var : String) (c : α) : String :=
  "    " ++ name ++ " = ad(ml(" ++ name ++ ", " ++ var ++ "), " ++ konst precision c ++ ");\n"

/-- The text of a polynomial that has a coefficient: a line with the last one, then one line for each other, from the one before the last down to the first, that multiplies by the
variable and adds it. -/
theorem w1_horner (precision : Precision) (name var : String) (coefficients : Array α) (c : α) (rest : List α) (h : coefficients.toList.reverse = c :: rest) :
    horner precision name coefficients var = first precision name c ++ String.join (rest.map (next precision name var)) := by
  have hl : coefficients.toList = rest.reverse ++ [c] := by
    have := congrArg List.reverse h
    simpa using this
  have hs : coefficients.size = rest.length + 1 := by
    rw [← Array.length_toList, hl]; simp
  have hc : ∀ i : ℕ, Rs.idx coefficients (i : ℤ) = Rs.idx (rest.reverse ++ [c]).toArray (i : ℤ) := by
    intro i; rw [← hl]
  have last : Rs.idx coefficients ((coefficients.size : ℤ) - 1) = c := by
    rw [hs, show ((rest.length + 1 : ℕ) : ℤ) - 1 = (rest.length : ℕ) by push_cast; ring, hc, LotC.idx_eq _ _ (by simp)]
    simp
  have order : ((Rs.rangeI 0 ((coefficients.size : ℤ) - 1)).reverse.toList.map fun j => Rs.idx coefficients j) = rest := by
    apply List.ext_getElem
    · simp [hs]
    · intro i h1 h2
      simp only [List.getElem_map, Array.getElem_toList, Array.getElem_reverse, LotC.rangeI_get, LotC.rangeI_size]
      have e : (0 : ℤ) + ((((coefficients.size : ℤ) - 1 - 0).toNat - 1 - i : ℕ) : ℤ) = ((rest.length - 1 - i : ℕ) : ℤ) := by
        rw [hs]; push_cast; omega
      rw [e, hc, LotC.idx_eq _ _ (by simp; omega)]
      simp only [Int.toNat_natCast, List.getElem_toArray]
      rw [List.getElem_append_left (by simp; omega), List.getElem_reverse]
      congr 1
      omega
  unfold horner
  dsimp only
  rw [← Array.forIn_toList]
  refine (texts _ (fun j => next precision name var (Rs.idx coefficients j)) _ _ (fun x s => rfl)).trans ?_
  have m : (Rs.rangeI 0 ((coefficients.size : ℤ) - 1)).reverse.toList.map (fun j => next precision name var (Rs.idx coefficients j)) = rest.map (next precision name var) := by
    conv_rhs => rw [← order]
    rw [List.map_map]
    rfl
  exact congrArg₂ (· ++ ·) (congrArg (first precision name) last) (congrArg String.join m)

/-- What the lines of `w1_horner` compute when `ad` and `ml` are the sum and the product: the polynomial with these coefficients, the first one being the constant term. -/
theorem w1_horner_value (x : ℝ) (coefficients : List ℝ) (c : ℝ) (rest : List ℝ) (h : coefficients.reverse = c :: rest) :
    rest.foldl (fun q a => q * x + a) c = ∑ i ∈ Finset.range coefficients.length, coefficients.getD i 0 * x ^ i := by
  have hl : coefficients = rest.reverse ++ [c] := by simpa using congrArg List.reverse h
  have S : ∀ (l : List ℝ) (a : ℝ), ∑ i ∈ Finset.range (l.reverse ++ [a]).length, (l.reverse ++ [a]).getD i 0 * x ^ i =
      (∑ i ∈ Finset.range l.reverse.length, l.reverse.getD i 0 * x ^ i) + a * x ^ l.length := by
    intro l a
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [List.getD_append _ _ _ _ (Finset.mem_range.1 hi)]
    · rw [List.getD_append_right _ _ _ _ (le_refl _)]
      simp
  have H : ∀ (l : List ℝ) (c : ℝ), l.foldl (fun q a => q * x + a) c = c * x ^ l.length + ∑ i ∈ Finset.range l.reverse.length, l.reverse.getD i 0 * x ^ i := by
    intro l
    induction l with
    | nil => intro c; simp
    | cons a l ih =>
      intro c
      rw [List.foldl_cons, ih, List.reverse_cons, S, List.length_cons, pow_succ]
      ring
  rw [hl, S, H]
  ring

/-- The line of an opcode: its name and its number. -/
def opcodeLine (α : Type) [Num α] (o : Opcode × String) : String := "const " ++ o.2 ++ ": u32 = " ++ toString (Opcode.code (α := α) o.1) ++ "u;\n"

/-- A function that gives a constant. -/
def constantLine (name text : String) : String := "fn " ++ name ++ "() -> R { return " ++ text ++ "; }\n"

/-- The constants of the shader, by name. The limit of the Mercator is 85.1° for pairs of 32-bit floats, and 10⁻⁹ under the pole for 64-bit ones. -/
def named (precision : Precision) : List (String × α) :=
  [("k_pi", (Num.pi : α)), ("k_tau", Rs.tau), ("k_halfpi", Rs.fracPi2), ("k_third", 1.0 / 3.0), ("k_fifth", 0.2), ("k_adj", Num.pi + 1.0e-12),
    ("k_merc_lim", match precision with | .DoubleFloat => Rs.toRadians 85.1 | .Float64 => Rs.fracPi2 - 1.0e-9), ("k_ce_limit", 2.623395162778), ("k_eps10", 1.0e-10),
    ("k_tmax", 2.0 / Num.sqrt Num.epsilon)]

/-- The three parts of a constant kept in 72 bits. -/
def parts (precision : Precision) (name : String) (high low : α) : String :=
  constantLine ("k_" ++ name ++ "_" ++ "a") (konst_part precision (split3 high low).1) ++
    constantLine ("k_" ++ name ++ "_" ++ "b") (konst_part precision (split3 high low).2.1) ++
    constantLine ("k_" ++ name ++ "_" ++ "c") (konst_part precision (split3 high low).2.2)

/-- The coefficients of the sine (`first` 3) and of the cosine (`first` 2) after their first term. -/
def alternating (first : ℤ) : Array α :=
  (Rs.rangeI 0 8).map fun j => (if Int.tmod j 2 = 0 then (-1.0 : α) else 1.0) / factorial (2 * j + first)

/-- The coefficients of the exponential. -/
def exponential : Array α := (Rs.rangeI 0 14).map fun n => (1.0 : α) / factorial n

/-- The generated part: one constant for each opcode, the named constants, the three parts of π/2 and of ln 2, then the sine and cosine and the exponential, whose polynomials are
those of `w1_horner`. -/
theorem w1_generated (precision : Precision) :
    generated (α := α) precision =
      String.join ((Opcode.ALL (α := α)).toList.map (opcodeLine α)) ++ String.join ((named (α := α) precision).map fun c => constantLine c.1 (konst precision c.2)) ++
        parts precision "pio2" (1.5707963267948966 : α) 6.123233995736766e-17 ++ parts precision "ln2" (0.6931471805599453 : α) 2.3190468138462996e-17 ++
        "fn poly_sc(r: R) -> SC {\n    let r2 = ml(r, r);\n" ++ horner precision "qs" (alternating (α := α) 3) "r2" ++ horner precision "qc" (alternating (α := α) 2) "r2" ++
        "    return SC(ad(r, ml(ml(r, r2), qs)), ad(c(1.0), ml(r2, qc)));\n}\n" ++
        "fn poly_exp(r: R) -> R {\n" ++ horner precision "q" (exponential (α := α)) "r" ++ "    return q;\n}\n" := by
  unfold generated
  dsimp only
  rw [← Array.forIn_toList]
  refine then_texts _ (opcodeLine α) _ _ _ _ (fun _ _ => rfl) ?_
  rw [← Array.forIn_toList]
  refine then_texts _ (fun c : String × α => constantLine c.1 (konst precision c.2)) _ _ _ _ (fun _ _ => rfl) ?_
  dsimp only
  rw [← Array.forIn_toList]
  refine then_texts _ (fun c : String × α × α => parts precision c.1 c.2.1 c.2.2) _ _ _ _ (fun c s => ?_) ?_
  · rw [← Array.forIn_toList]
    refine then_texts (β := String × α) _ (fun p => constantLine ("k_" ++ c.1 ++ "_" ++ p.1) (konst_part precision p.2)) _ _ _ _ (fun p s => ?_) ?_
    · have e : "fn k_" = "fn " ++ "k_" := rfl
      simp only [constantLine, e, ← String.append_assoc]
      rfl
    · simp only [parts, List.map_cons, List.map_nil, String.join_cons, String.join_nil, String.append_empty, String.append_assoc]
      rfl
  · have e : (13 : ℤ) + 1 = 14 := rfl
    simp only [named, alternating, exponential, e, Id.run, pure, List.map_cons, List.map_nil, String.join_cons, String.join_nil, String.append_empty, String.empty_append, String.append_assoc]
    cases precision <;> rfl

/-- The coefficients of the two polynomials are those of the series: −1/3!, 1/5!, … for the sine, −1/2!, 1/4!, … for the cosine, 1/n! for the exponential. -/
theorem w1_coefficients :
    (alternating (α := ℝ) 3).toList = (List.range 8).map (fun j => (-1 : ℝ) ^ (j + 1) / (2 * j + 3).factorial) ∧
      (alternating (α := ℝ) 2).toList = (List.range 8).map (fun j => (-1 : ℝ) ^ (j + 1) / (2 * j + 2).factorial) ∧
      (exponential (α := ℝ)).toList = (List.range 14).map (fun n => (1 : ℝ) / n.factorial) := by
  have F : ∀ n : ℕ, factorial (α := ℝ) (n : ℤ) = n.factorial := by
    intro n
    unfold factorial
    rw [← Array.foldl_toList]
    have e : ((Rs.rangeI 1 ((n : ℤ) + 1)).map (fun x => (Num.ofInt x : ℝ))).toList = (List.range n).map (fun k => ((k + 1 : ℕ) : ℝ)) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [Array.getElem_toList, Array.getElem_map, LotC.rangeI_get, List.getElem_map, List.getElem_range]
        show (((1 : ℤ) + (i : ℤ) : ℤ) : ℝ) = _
        push_cast
        ring
    rw [e]
    clear e
    induction n with
    | zero => simp only [List.range_zero, List.map_nil, List.foldl_nil, Nat.factorial_zero, Nat.cast_one]; norm_num
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, ih, Nat.factorial_succ]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      push_cast
      ring
  have A : ∀ first : ℕ, (alternating (α := ℝ) first).toList = (List.range 8).map (fun j => (-1 : ℝ) ^ (j + 1) / (2 * j + first).factorial) := by
    intro first
    unfold alternating
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [Array.getElem_toList, Array.getElem_map, LotC.rangeI_get, List.getElem_map, List.getElem_range, zero_add]
      rw [show (2 : ℤ) * (i : ℤ) + (first : ℤ) = ((2 * i + first : ℕ) : ℤ) by push_cast; ring, F]
      congr 1
      have hi : i < 8 := by simpa using h2
      interval_cases i <;> norm_num
  refine ⟨A 3, A 2, ?_⟩
  unfold exponential
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [Array.getElem_toList, Array.getElem_map, LotC.rangeI_get, List.getElem_map, List.getElem_range, zero_add]
    rw [F]
    norm_num

/-- The shader: the bindings and the arithmetic of the precision, the generated constants, the product of the pairs, the reads and writes, the interpreter, and at the end the
self-check. The product and the self-check are there for pairs only. -/
theorem w1_source (precision : Precision) (product : Product) :
    let file := fun path => Rs.fromUtf8Lossy ((Rs.World.files path).getD #[])
    source (α := α) precision product = match precision with
      | .Float64 => file "src/gpu/wgsl/bindings_f64.wgsl" ++ file "src/gpu/wgsl/prelude_f64.wgsl" ++ generated (α := α) .Float64 ++ precision_io (α := α) .Float64 ++
          file "src/gpu/wgsl/interpreter.wgsl"
      | .DoubleFloat => file "src/gpu/wgsl/bindings_df.wgsl" ++ file "src/gpu/wgsl/prelude_df.wgsl" ++ generated (α := α) .DoubleFloat ++
          (match product with
            | .Fma => "fn two_prod(a: f32, b: f32) -> DF { let p = bar(a * b); return DF(p, fma(a, b, -p)); }\n"
            | .Dekker => "fn two_prod(a: f32, b: f32) -> DF { return two_prod_dekker(a, b); }\n") ++
          precision_io (α := α) .DoubleFloat ++ file "src/gpu/wgsl/interpreter.wgsl" ++ file "src/gpu/wgsl/canary_df.wgsl" := by
  dsimp only
  cases precision
  · unfold source
    simp only [reduceCtorEq, ite_false, ite_true]
    simp [String.append_assoc, Id.run]
  · unfold source
    simp only [reduceCtorEq, ite_false, ite_true]
    cases product <;> simp [String.append_assoc, Id.run]

end ProjModel.W1Shader
