import ProjProofs.Core.U5Dots

/-! # `network_http`: addresses and redirections -/

set_option linter.unusedSectionVars false

namespace ProjModel.U5Url

open LotC Gen.network_http U5Http

variable {α : Type} [Num α]

private theorem u5_str (a b : String) : a = b ↔ a.toList = b.toList := String.toList_inj.symm

private theorem u5_locate_iff (f : Char → Bool) (l : List Char) (k : ℕ) : (Rs.locate (Rs.pFn f) l k).isSome = l.any f := by
  induction l generalizing k with
  | nil => rfl
  | cons c l ih =>
    unfold Rs.locate
    by_cases h : f c = true
    · simp [Rs.pFn, h]
    · simp [Rs.pFn, h, ih]

/-- A text has one of these characters. -/
theorem u5_contains (f : Char → Bool) (s : String) : Rs.contains s (Rs.pFn f) = true ↔ ∃ c ∈ s.toList, f c = true := by
  unfold Rs.contains; rw [u5_locate_iff, List.any_eq_true]

theorem u5_strip (s p t : String) : Rs.stripPrefix s (Rs.pStr p) = some t ↔ s = p ++ t := by
  unfold Rs.stripPrefix Rs.pStr
  rw [u5_str, String.toList_append]
  by_cases h : p.toList.isPrefixOf s.toList = true
  · obtain ⟨r, e⟩ := List.isPrefixOf_iff_prefix.1 h
    simp only [h, if_true, Option.map_some, Option.some.injEq]
    rw [← e, show p.length = p.toList.length from String.length_toList.symm, List.drop_left]
    constructor
    · rintro rfl; simp
    · intro k; rw [List.append_cancel_left k]; simp
  · simp only [h, Bool.false_eq_true, if_false, Option.map_none]
    constructor
    · intro k; cases k
    · intro k; exact absurd (List.isPrefixOf_iff_prefix.2 ⟨_, k.symm⟩) h

theorem u5_starts (s p : String) : Rs.startsWith s (Rs.pStr p) = true ↔ ∃ t, s = p ++ t := by
  have : Rs.startsWith s (Rs.pStr p) = (Rs.stripPrefix s (Rs.pStr p)).isSome := by unfold Rs.startsWith Rs.stripPrefix; rw [Option.isSome_map]
  rw [this, Option.isSome_iff_exists]
  exact exists_congr fun t => u5_strip s p t

/-- The front of an address. -/
def u5_scheme (https : Bool) : String := if https = true then "https://" else "http://"

/-- No carriage return, no new line and no space. -/
def u5_clean (s : String) : Prop := '\r' ∉ s.toList ∧ '\n' ∉ s.toList ∧ ' ' ∉ s.toList

private theorem u5_dirty (s : String) : Rs.contains s (Rs.pAny #['\r', '\n', ' ']) = true ↔ ¬ u5_clean s := by
  unfold Rs.pAny
  rw [u5_contains]
  unfold u5_clean
  constructor
  · rintro ⟨c, h, k⟩ ⟨a, b, d⟩
    simp at k
    rcases k with rfl | rfl | rfl
    · exact a h
    · exact b h
    · exact d h
  · intro h
    by_contra g
    refine h ⟨fun k => g ⟨_, k, by simp⟩, fun k => g ⟨_, k, by simp⟩, fun k => g ⟨_, k, by simp⟩⟩

private theorem u5_empty (t : String) : t.isEmpty = true ↔ t = "" := String.isEmpty_iff

/-- What an address is read as, for every text: `http://` or `https://`, then the server up to the first `/`, then the path from this `/` on, which is
`/` when there is none. It is refused exactly when it starts otherwise, when what follows has a line end or a space, when the server is empty or has
an `@` (a name or a password is not sent), or when its host and its port cannot be cut; the port not written is 443 or 80. -/
theorem u5_parse_http_url (url : String) (t : HttpTarget) :
    parse_http_url (α := α) url = some t ↔ ∃ server tail, url = u5_scheme t.https ++ server ++ tail ∧ u5_clean (server ++ tail) ∧ '/' ∉ server.toList ∧
      ((tail = "" ∧ t.path = "/") ∨ (tail.toList.head? = some '/' ∧ t.path = tail)) ∧ server ≠ "" ∧ '@' ∉ server.toList ∧
      split_host_port (α := α) server (if t.https = true then 443 else 80) = some (t.host, t.port) := by
  have rest_ok : ∀ (b : Bool) (rest : String), url = u5_scheme b ++ rest →
      ((do
        if (rest.isEmpty = true) ∨ ((Rs.contains rest (Rs.pAny #['\r', '\n', ' '])) = true) then
          return (← none)
        let (authority, path) := match Rs.splitOnce rest (Rs.pChar '/') with | some (authority, path) => (authority, "/" ++ path) | none => (rest, "/")
        if (authority.isEmpty = true) ∨ ((Rs.contains authority (Rs.pChar '@')) = true) then
          return (← none)
        let t'3 ← (split_host_port (α := α)) authority (if b = true then (443 : Int) else (80 : Int))
        let (host, port) := t'3
        some ({ https := b, host := host, port := port, path := path } : HttpTarget)) = some t ↔
      b = t.https ∧ ∃ server tail, rest = server ++ tail ∧ u5_clean (server ++ tail) ∧ '/' ∉ server.toList ∧
        ((tail = "" ∧ t.path = "/") ∨ (tail.toList.head? = some '/' ∧ t.path = tail)) ∧ server ≠ "" ∧ '@' ∉ server.toList ∧
        split_host_port (α := α) server (if t.https = true then 443 else 80) = some (t.host, t.port)) := by
    intro b rest _
    have first : ∀ u v : List Char, '/' ∉ u → (v = [] ∨ v.head? = some '/') → (u ++ v).takeWhile (fun d => decide (d ≠ '/')) = u := by
      intro u v hu hv
      rw [List.takeWhile_append_of_pos (by intro d hd; simp; rintro rfl; exact hu hd)]
      cases v with
      | nil => simp
      | cons d v =>
        have : d = '/' := by simpa using hv
        subst this; simp
    obtain ⟨sv, pth, tl, hm, hr, hno, hcase⟩ : ∃ sv pth tl, (match Rs.splitOnce rest (Rs.pChar '/') with | some (authority, path) => (authority, "/" ++ path) | none => (rest, "/")) = (sv, pth) ∧
        rest = sv ++ tl ∧ '/' ∉ sv.toList ∧ ((tl = "" ∧ pth = "/") ∨ (tl.toList.head? = some '/' ∧ pth = tl)) := by
      cases h : Rs.splitOnce rest (Rs.pChar '/') with
      | none => exact ⟨rest, "/", "", rfl, by simp, (u5_split_once_none _ _).1 h, .inl ⟨rfl, rfl⟩⟩
      | some r =>
        obtain ⟨h1, h2⟩ := (u5_split_once _ _ _ _).1 h
        refine ⟨r.1, "/" ++ r.2, "/" ++ r.2, rfl, ?_, h2, .inr ⟨by rw [String.toList_append]; rfl, rfl⟩⟩
        rw [u5_str, h1, String.toList_append, String.toList_append]; rfl
    have emp : ∀ tail : String, tail = "" → tail.toList = [] := by rintro _ rfl; rfl
    have uniq : ∀ server tail P, rest = server ++ tail → '/' ∉ server.toList → ((tail = "" ∧ P = "/") ∨ (tail.toList.head? = some '/' ∧ P = tail)) →
        server = sv ∧ tail = tl ∧ P = pth := by
      intro server tail P h1 h2 h3
      have c1 : tail.toList = [] ∨ tail.toList.head? = some '/' := h3.imp (fun k => emp _ k.1) (fun k => k.1)
      have c2 : tl.toList = [] ∨ tl.toList.head? = some '/' := hcase.imp (fun k => emp _ k.1) (fun k => k.1)
      have e : server.toList ++ tail.toList = sv.toList ++ tl.toList := by rw [← String.toList_append, ← String.toList_append, ← h1, hr]
      have q := first _ _ h2 c1
      rw [e, first _ _ hno c2] at q
      rw [q] at e
      have e2 : tail = tl := (u5_str _ _).2 (List.append_cancel_left e)
      refine ⟨(u5_str _ _).2 q.symm, e2, ?_⟩
      subst e2
      rcases h3 with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases hcase with ⟨k3, k4⟩ | ⟨k3, k4⟩
      · rw [k2, k4]
      · rw [k1] at k3; cases k3
      · rw [k3] at k1; cases k1
      · rw [k2, k4]
    rw [hm]
    dsimp only
    by_cases g : (rest.isEmpty = true) ∨ ((Rs.contains rest (Rs.pAny #['\r', '\n', ' '])) = true)
    · rw [ite_eq_left g]
      constructor
      · intro k; cases k
      · rintro ⟨_, server, tail, h1, h2, _, _, h3, _⟩
        rcases g with g | g
        · have := (u5_empty _).1 g
          rw [h1] at this
          have := (u5_str _ _).1 this
          rw [String.toList_append] at this
          exact absurd ((u5_str _ _).2 (List.append_eq_nil_iff.1 this).1) h3
        · rw [u5_dirty, h1] at g; exact absurd h2 g
    rw [ite_eq_right g]
    rw [not_or, u5_dirty, not_not] at g
    by_cases a : (sv.isEmpty = true) ∨ ((Rs.contains sv (Rs.pChar '@')) = true)
    · rw [ite_eq_left a]
      constructor
      · intro k; cases k
      · rintro ⟨_, server, tail, h1, _, h2, h3, h4, h5, _⟩
        obtain ⟨rfl, _, _⟩ := uniq _ _ _ h1 h2 h3
        rcases a with a | a
        · exact absurd ((u5_empty _).1 a) h4
        · unfold Rs.pChar at a
          obtain ⟨c, hc, k⟩ := (u5_contains _ _).1 a
          have : c = '@' := by simpa using k
          subst this; exact absurd hc h5
    rw [ite_eq_right a]
    rw [not_or] at a
    have a1 : sv ≠ "" := fun k => a.1 ((u5_empty _).2 k)
    have a2 : '@' ∉ sv.toList := fun k => a.2 ((u5_contains _ _).2 ⟨_, k, by simp⟩)
    refine Option.bind_eq_some_iff.trans ?_
    constructor
    · rintro ⟨⟨h, p⟩, h1, h2⟩
      cases h2
      exact ⟨rfl, sv, tl, hr, by rw [← hr]; exact g.2, hno, hcase, a1, a2, h1⟩
    · rintro ⟨rfl, server, tail, h1, _, h2, h3, _, _, h4⟩
      obtain ⟨rfl, _, k⟩ := uniq _ _ _ h1 h2 h3
      exact ⟨_, h4, by rw [← k]⟩
  have flat : ∀ (b : Bool) (rest : String), url = u5_scheme b ++ rest → ((b = t.https ∧ ∃ server tail, rest = server ++ tail ∧ u5_clean (server ++ tail) ∧ '/' ∉ server.toList ∧
        ((tail = "" ∧ t.path = "/") ∨ (tail.toList.head? = some '/' ∧ t.path = tail)) ∧ server ≠ "" ∧ '@' ∉ server.toList ∧
        split_host_port (α := α) server (if t.https = true then 443 else 80) = some (t.host, t.port)) ↔
      ∃ server tail, url = u5_scheme t.https ++ server ++ tail ∧ u5_clean (server ++ tail) ∧ '/' ∉ server.toList ∧
      ((tail = "" ∧ t.path = "/") ∨ (tail.toList.head? = some '/' ∧ t.path = tail)) ∧ server ≠ "" ∧ '@' ∉ server.toList ∧
      split_host_port (α := α) server (if t.https = true then 443 else 80) = some (t.host, t.port)) := by
    intro b rest hb
    constructor
    · rintro ⟨rfl, server, tail, h1, h⟩
      exact ⟨server, tail, by rw [hb, h1, String.append_assoc], h⟩
    · rintro ⟨server, tail, h1, h⟩
      rw [hb, String.append_assoc] at h1
      have e : b = t.https := by
        have := (u5_str _ _).1 h1
        cases b <;> cases k : t.https <;> rw [k] at this
        · simp only [u5_scheme, String.toList_append] at this; exact absurd this (by simp)
        · simp only [u5_scheme, String.toList_append] at this; exact absurd this (by simp)
      subst e
      refine ⟨rfl, server, tail, ?_, h⟩
      rw [u5_str, String.toList_append, String.toList_append] at h1
      exact (u5_str _ _).2 (List.append_cancel_left h1)
  unfold parse_http_url
  dsimp only
  cases h1 : Rs.stripPrefix url (Rs.pStr "https://") with
  | some rest =>
    have e := (u5_strip _ _ _).1 h1
    exact (rest_ok true rest e).trans (flat true rest e)
  | none =>
    cases h2 : Rs.stripPrefix url (Rs.pStr "http://") with
    | some rest =>
      have e := (u5_strip _ _ _).1 h2
      exact (rest_ok false rest e).trans (flat false rest e)
    | none =>
      constructor
      · intro k; cases k
      · rintro ⟨server, tail, k, _⟩
        rw [String.append_assoc] at k
        unfold u5_scheme at k
        split at k
        · rw [(u5_strip _ _ _).2 k] at h1; cases h1
        · rw [(u5_strip _ _ _).2 k] at h2; cases h2

/-- A server that an address can name without a doubt: not empty, no bracket in front, none of `/`, `@`, line ends and spaces. -/
def u5_plain (h : String) : Prop := h ≠ "" ∧ h.toList.head? ≠ some '[' ∧ '/' ∉ h.toList ∧ '@' ∉ h.toList ∧ u5_clean h

/-- An address written from the text of a server, a port and a path is read back as the host this text stands for, the port and the path. -/
theorem u5_url_back (https : Bool) (h host path : String) (p : ℤ) (h1 : h ≠ "") (h3 : '/' ∉ h.toList) (h4 : '@' ∉ h.toList) (h5 : u5_clean h)
    (cut : ∀ d, split_host_port (α := α) (h ++ ":" ++ toString p) d = some (host, p)) (p0 : 0 ≤ p) (hp : path.toList.head? = some '/')
    (hc : u5_clean path) :
    parse_http_url (α := α) (u5_scheme https ++ h ++ ":" ++ toString p ++ path) = some ⟨https, host, p, path⟩ := by
  have dg : ∀ c ∈ (toString p).toList, 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
    intro c hc
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le p0
    rw [show toString (n : ℤ) = String.ofList (Nat.toDigits 10 n) from rfl, String.toList_ofList] at hc
    have k := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) hc
    unfold Char.isDigit at k
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at k
    exact ⟨UInt32.le_iff_toNat_le.mp k.1, UInt32.le_iff_toNat_le.mp k.2⟩
  have no : ∀ c : Char, c ∉ h.toList → c ≠ ':' → ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) → c ∉ (h ++ ":" ++ toString p).toList := by
    intro c a b d k
    simp only [String.toList_append, List.mem_append] at k
    rcases k with (k | k) | k
    · exact a k
    · exact b (by simpa using k)
    · exact d (dg c k)
  have no' : ∀ c : Char, c ∉ h.toList → c ∉ path.toList → c ≠ ':' → ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) → c ∉ (h ++ ":" ++ toString p ++ path).toList := by
    intro c a a' b d k
    rw [String.toList_append, List.mem_append] at k
    exact k.elim (no c a b d) a'
  refine (u5_parse_http_url _ _).2 ⟨h ++ ":" ++ toString p, path, by simp only [String.append_assoc], ⟨?_, ?_, ?_⟩, ?_, .inr ⟨hp, rfl⟩, ?_, ?_, ?_⟩
  · exact no' _ h5.1 hc.1 (by decide) (by decide)
  · exact no' _ h5.2.1 hc.2.1 (by decide) (by decide)
  · exact no' _ h5.2.2 hc.2.2 (by decide) (by decide)
  · exact no _ h3 (by decide) (by decide)
  · intro k
    have := (u5_str _ _).1 k
    simp at this
  · exact no _ h4 (by decide) (by decide)
  · exact cut _

/-- A host as an address writes it: in brackets when it has a colon, as an IPv6 address has. -/
theorem u5_uri_host (t : HttpTarget) :
    HttpTarget.uri_host (α := α) t = if ':' ∈ t.host.toList then "[" ++ t.host ++ "]" else t.host := by
  unfold HttpTarget.uri_host Rs.pChar
  have e : Rs.contains t.host (Rs.pFn fun x => x == ':') = true ↔ ':' ∈ t.host.toList := by
    rw [u5_contains]; simp
  by_cases h : ':' ∈ t.host.toList
  · rw [ite_eq_left h, ite_eq_left (e.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun k => h (e.1 k))]

/-- The host written for an address, with the port, is cut back in the same two: for a name, an IPv4 address and an IPv6 one. -/
theorem u5_uri_host_back (t : HttpTarget) (hh : u5_plain t.host) (nb : ']' ∉ t.host.toList) (p0 : 0 ≤ t.port) (p1 : t.port ≤ 65535) (d : ℤ) :
    split_host_port (α := α) (HttpTarget.uri_host (α := α) t ++ ":" ++ toString t.port) d = some (t.host, t.port) := by
  obtain ⟨k1, _, k3⟩ := u5_host_port_back (α := α) t.host t.port d hh.1 p0 p1
  rw [u5_uri_host]
  split
  · have := (k3 nb).1
    rw [← this]
    congr 1
    simp [u5_str]
  · exact k1 hh.2.1

/-- What stands before the first `c`, all of the text when it has none. -/
def u5_before (c : Char) (s : String) : String := ((Rs.splitOnce s (Rs.pChar c)).map Prod.fst).getD s

/-- What stands from the first `c` on, nothing when the text has none. -/
def u5_from (c : Char) (s : String) : String := ((Rs.splitOnce s (Rs.pChar c)).map fun p => String.singleton c ++ p.2).getD ""

theorem u5_cut (c : Char) (s : String) : s = u5_before c s ++ u5_from c s ∧ c ∉ (u5_before c s).toList ∧
    ((u5_from c s = "" ∧ c ∉ s.toList) ∨ (u5_from c s).toList.head? = some c) := by
  unfold u5_before u5_from
  cases h : Rs.splitOnce s (Rs.pChar c) with
  | none =>
    have k := (u5_split_once_none s c).1 h
    exact ⟨by simp, k, Or.inl ⟨rfl, k⟩⟩
  | some p =>
    obtain ⟨h1, h2⟩ := (u5_split_once s p.1 p.2 c).1 h
    refine ⟨?_, h2, Or.inr ?_⟩
    · rw [u5_str, h1]; simp
    · simp

/-- The folder of a path: what stands before its last `/`. -/
def u5_folder (s : String) : String := ((Rs.rsplitOnce s (Rs.pChar '/')).map Prod.fst).getD ""

/-- The path a relative reference leads to, from the path of now (RFC 3986, 5.2.2). `base` is the path of now with its query. -/
def u5_reference (α : Type) [Num α] (base loc : String) : String :=
  (if loc = "" then base else if u5_before '?' loc = "" then u5_before '?' base else
    if Rs.startsWith (u5_before '?' loc) (Rs.pChar '/') = true then without_dot_segments (α := α) (u5_before '?' loc)
    else without_dot_segments (α := α) (u5_folder (u5_before '?' base) ++ "/" ++ u5_before '?' loc)) ++ u5_from '?' loc

/-- Where a redirection leads, for every text, `loc` without its fragment. To itself when it is a whole address; to the server it names, with the scheme of
now, when it starts with `//`; to the same server, same port written, for any other, at the path of `u5_reference`. What has a `:` in its first segment is
refused: it is the address of another scheme. -/
theorem u5_resolve_location (cur : HttpTarget) (location u : String) :
    let loc := u5_before '#' location
    resolve_location (α := α) cur location = some u ↔ (Gen.network.is_http (α := α) loc = true ∧ u = loc) ∨
      (Gen.network.is_http (α := α) loc = false ∧ (∃ rest, loc = "//" ++ rest) ∧ u = (if cur.https = true then "https" else "http") ++ ":" ++ loc) ∨
      (Gen.network.is_http (α := α) loc = false ∧ (¬ ∃ rest, loc = "//" ++ rest) ∧ ':' ∉ (u5_before '/' (u5_before '?' loc)).toList ∧
        u = u5_scheme cur.https ++ HttpTarget.uri_host (α := α) cur ++ ":" ++ toString cur.port ++ u5_reference α cur.path loc) := by
  intro loc
  have before : ∀ (c : Char) (s : String), (Option.map (fun x : String × String => match x with | (head, _) => head) (Rs.splitOnce s (Rs.pChar c))).getD s = u5_before c s := by
    intro c s; unfold u5_before; cases Rs.splitOnce s (Rs.pChar c) <;> rfl
  have folder : ∀ s : String, (Option.map (fun x : String × String => match x with | (head, _) => head) (Rs.rsplitOnce s (Rs.pChar '/'))).getD "" = u5_folder s := by
    intro s; unfold u5_folder; cases Rs.rsplitOnce s (Rs.pChar '/') <;> rfl
  have colon : ∀ s : String, Rs.contains s (Rs.pChar ':') = true ↔ ':' ∈ s.toList := by
    intro s; unfold Rs.pChar; rw [u5_contains]; simp
  unfold resolve_location
  simp only [id_run, id_pure, before, folder]
  show (if Gen.network.is_http (α := α) loc = true then _ else _) = _ ↔ _
  by_cases h : Gen.network.is_http (α := α) loc = true
  · rw [if_pos h]
    simp only [h, Bool.true_eq_false, false_and, or_false, true_and, Option.some.injEq]
    exact eq_comm
  rw [if_neg h]
  have h' : Gen.network.is_http (α := α) loc = false := by simpa using h
  by_cases g : Rs.startsWith loc (Rs.pStr "//") = true
  · rw [if_pos g]
    have g' := (u5_starts _ _).1 g
    simp only [h', g', Bool.false_eq_true, false_and, false_or, true_and, not_true, or_false, Option.some.injEq]
    exact eq_comm
  rw [if_neg g]
  have g' : ¬ ∃ rest, loc = "//" ++ rest := fun k => g ((u5_starts _ _).2 k)
  have e : (if cur.https = true then "https" else "http") ++ "://" = u5_scheme cur.https := by unfold u5_scheme; cases cur.https <;> rfl
  have fin : ∀ path query : String, path = u5_before '?' loc → query = u5_from '?' loc →
      ((if Rs.contains (u5_before '/' path) (Rs.pChar ':') = true then none else
        some ((if cur.https = true then "https" else "http") ++ "://" ++ HttpTarget.uri_host (α := α) cur ++ ":" ++ toString cur.port ++
          (if loc.isEmpty = true then cur.path else if path.isEmpty = true then u5_before '?' cur.path else
            if Rs.startsWith path (Rs.pChar '/') = true then without_dot_segments (α := α) path
            else without_dot_segments (α := α) (u5_folder (u5_before '?' cur.path) ++ "/" ++ path)) ++ query)) = some u ↔
        ':' ∉ (u5_before '/' (u5_before '?' loc)).toList ∧
          u = u5_scheme cur.https ++ HttpTarget.uri_host (α := α) cur ++ ":" ++ toString cur.port ++ u5_reference α cur.path loc) := by
    rintro _ _ rfl rfl
    by_cases k : ':' ∈ (u5_before '/' (u5_before '?' loc)).toList
    · rw [if_pos ((colon _).2 k)]
      simp [k]
    rw [if_neg fun q => k ((colon _).1 q), e]
    unfold u5_reference
    simp only [k, not_false_eq_true, true_and, Option.some.injEq, u5_empty, String.append_assoc]
    exact eq_comm
  simp only [h', g', Bool.false_eq_true, false_and, false_or, true_and, not_false_eq_true]
  cases hq : Rs.splitOnce loc (Rs.pChar '?') with
  | none =>
    refine Iff.trans (Eq.to_iff (congrArg (fun x => x = some u) ?_)) (fin loc "" (by unfold u5_before; rw [hq]; rfl) (by unfold u5_from; rw [hq]; rfl))
    rfl
  | some p =>
    refine Iff.trans (Eq.to_iff (congrArg (fun x => x = some u) ?_)) (fin p.1 ("?" ++ p.2) (by unfold u5_before; rw [hq]; rfl) (by unfold u5_from; rw [hq]; rfl))
    rfl

private theorem u5_mem_before (c d : Char) (s : String) (h : d ∈ (u5_before c s).toList) : d ∈ s.toList := by
  rw [(u5_cut c s).1, String.toList_append]; exact List.mem_append_left _ h

private theorem u5_mem_from (c d : Char) (s : String) (h : d ∈ (u5_from c s).toList) : d ∈ s.toList := by
  rw [(u5_cut c s).1, String.toList_append]; exact List.mem_append_right _ h

private theorem u5_mem_folder (d : Char) (s : String) (h : d ∈ (u5_folder s).toList) : d ∈ s.toList := by
  unfold u5_folder at h
  cases e : Rs.rsplitOnce s (Rs.pChar '/') with
  | none => rw [e] at h; simp at h
  | some p =>
    rw [e] at h
    rw [((u5_rsplit_once s p.1 p.2 '/').1 e).1]
    exact List.mem_append_left _ h

/-- The path a relative reference leads to starts with `/` when the one of now does, and has no character that neither of the two has. -/
theorem u5_reference_path (base loc : String) (hb : base.toList.head? = some '/') :
    (u5_reference α base loc).toList.head? = some '/' ∧ ∀ d ∈ (u5_reference α base loc).toList, d ∈ base.toList ∨ d ∈ loc.toList := by
  have hb' : (u5_before '?' base).toList.head? = some '/' := by
    obtain ⟨h1, _, h3⟩ := u5_cut '?' base
    have h4 := congrArg (fun s => s.toList.head?) h1
    simp only [String.toList_append, hb] at h4
    cases q : (u5_before '?' base).toList with
    | cons c l => rw [q] at h4; simpa using h4.symm
    | nil =>
      rw [q] at h4
      rcases h3 with ⟨h3, _⟩ | h3
      · rw [h3] at h4; cases h4
      · rw [List.nil_append, h3] at h4; cases h4
  have root : '/' ∈ base.toList := List.mem_of_mem_head? hb
  have main : ∀ p : String, p.toList.head? = some '/' → (∀ d ∈ p.toList, d ∈ base.toList ∨ d ∈ loc.toList) →
      (p ++ u5_from '?' loc).toList.head? = some '/' ∧ ∀ d ∈ (p ++ u5_from '?' loc).toList, d ∈ base.toList ∨ d ∈ loc.toList := by
    intro p h1 h2
    rw [String.toList_append]
    refine ⟨by rw [List.head?_append, h1]; rfl, fun d hd => ?_⟩
    rcases List.mem_append.1 hd with hd | hd
    · exact h2 d hd
    · exact Or.inr (u5_mem_from _ _ _ hd)
  unfold u5_reference
  split_ifs with h1 h2 h3
  · exact main _ hb fun d hd => Or.inl hd
  · exact main _ hb' fun d hd => Or.inl (u5_mem_before _ _ _ hd)
  · have : (u5_before '?' loc).toList.head? = some '/' := by
      unfold Rs.startsWith Rs.pChar Rs.pFn at h3
      cases q : (u5_before '?' loc).toList with
      | nil => rw [q] at h3; cases h3
      | cons c l => rw [q] at h3; by_cases e : c = '/' <;> simp_all
    obtain ⟨g1, _, g3⟩ := U5Dots.u5_no_dots (α := α) _ this
    exact main _ g1 fun d hd => Or.inr (u5_mem_before _ _ _ (g3 d hd))
  · have : (u5_folder (u5_before '?' base) ++ "/" ++ u5_before '?' loc).toList.head? = some '/' := by
      obtain ⟨l, hl⟩ : ∃ l, (u5_before '?' base).toList = '/' :: l := by
        cases q : (u5_before '?' base).toList with
        | nil => rw [q] at hb'; cases hb'
        | cons c l => rw [q] at hb'; cases hb'; exact ⟨l, rfl⟩
      unfold u5_folder
      cases e : Rs.rsplitOnce (u5_before '?' base) (Rs.pChar '/') with
      | none => simp
      | some p =>
        have h5 := ((u5_rsplit_once _ p.1 p.2 '/').1 e).1
        rw [hl] at h5
        simp only [Option.map_some, Option.getD_some, String.toList_append]
        cases q : p.1.toList with
        | nil => simp
        | cons c m => rw [q] at h5; simp only [List.cons_append, List.cons.injEq] at h5; simp [← h5.1]
    obtain ⟨g1, _, g3⟩ := U5Dots.u5_no_dots (α := α) _ this
    refine main _ g1 fun d hd => ?_
    have := g3 d hd
    simp only [String.toList_append, List.mem_append] at this
    rcases this with (h5 | h5) | h5
    · exact Or.inl (u5_mem_before _ _ _ (u5_mem_folder _ _ h5))
    · have : d = '/' := by simpa using h5
      subst this; exact Or.inl root
    · exact Or.inr (u5_mem_before _ _ _ h5)

/-- A redirection without a scheme or a server stays on the server, whatever its text: what is asked next is the same scheme, host and port, with the path
that the reference leads to. -/
theorem u5_same_server (cur : HttpTarget) (location : String) (hh : u5_plain cur.host) (nb : ']' ∉ cur.host.toList) (p0 : 0 ≤ cur.port) (p1 : cur.port ≤ 65535)
    (hp : cur.path.toList.head? = some '/') (hc : u5_clean cur.path) (hl : u5_clean location) (no : Gen.network.is_http (α := α) (u5_before '#' location) = false)
    (h2 : ¬ ∃ rest, u5_before '#' location = "//" ++ rest) (h3 : ':' ∉ (u5_before '/' (u5_before '?' (u5_before '#' location))).toList) :
    (resolve_location (α := α) cur location).bind (parse_http_url (α := α)) = some { cur with path := u5_reference α cur.path (u5_before '#' location) } := by
  rw [(u5_resolve_location cur location _).2 (.inr (.inr ⟨no, h2, h3, rfl⟩)), Option.bind_some]
  obtain ⟨r1, r2⟩ := u5_reference_path (α := α) cur.path (u5_before '#' location) hp
  have clean : u5_clean (u5_reference α cur.path (u5_before '#' location)) :=
    ⟨fun k => (r2 _ k).elim hc.1 fun k => hl.1 (u5_mem_before _ _ _ k), fun k => (r2 _ k).elim hc.2.1 fun k => hl.2.1 (u5_mem_before _ _ _ k),
      fun k => (r2 _ k).elim hc.2.2 fun k => hl.2.2 (u5_mem_before _ _ _ k)⟩
  have cut := u5_uri_host_back (α := α) cur hh nb p0 p1
  obtain ⟨g1, _, g3, g4, g5, g6, g7⟩ := hh
  have keep : ∀ c : Char, c ∉ cur.host.toList → c ≠ '[' → c ≠ ']' → c ∉ (HttpTarget.uri_host (α := α) cur).toList := by
    intro c a b d
    rw [u5_uri_host]
    split
    · simp [a, b, d]
    · exact a
  refine u5_url_back cur.https _ cur.host _ cur.port ?_ (keep _ g3 (by decide) (by decide)) (keep _ g4 (by decide) (by decide))
    ⟨keep _ g5 (by decide) (by decide), keep _ g6 (by decide) (by decide), keep _ g7 (by decide) (by decide)⟩ cut p0 r1 clean
  rw [u5_uri_host]
  split
  · intro k; have := (u5_str _ _).1 k; simp at this
  · exact g1

/-- A redirection to `//server/path` leads to that server, with the scheme of now: it is read as the whole address `scheme://server/path`. -/
theorem u5_other_server (cur : HttpTarget) (rest : String) (hr : '#' ∉ rest.toList) :
    resolve_location (α := α) cur ("//" ++ rest) = some (u5_scheme cur.https ++ rest) := by
  have whole : u5_before '#' ("//" ++ rest) = "//" ++ rest := by
    unfold u5_before; rw [(u5_split_once_none _ _).2 (by simpa using hr)]; rfl
  have no : Gen.network.is_http (α := α) ("//" ++ rest) = false := by
    rw [Bool.eq_false_iff]
    unfold Gen.network.is_http
    rw [ne_eq, Bool.or_eq_true, u5_starts, u5_starts]
    rintro (⟨t, k⟩ | ⟨t, k⟩) <;> (have := congrArg (fun s => s.toList.head?) k; simp at this)
  refine (u5_resolve_location cur _ _).2 (.inr (.inl ⟨by rw [whole]; exact no, ⟨rest, whole⟩, ?_⟩))
  rw [whole]
  unfold u5_scheme
  cases cur.https <;> simp [u5_str]

end ProjModel.U5Url
