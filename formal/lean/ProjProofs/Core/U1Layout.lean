import ProjProofs.LemmasC
import ProjModel.Gen.bin.cs2cs

/-! # `cs2cs`: what a CRS of the database looks like -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.U1Layout

open Gen.bin.cs2cs Gen.outside LotC

variable {α : Type} [Num α]

/-- The first row of the answer to a question about `registry` and `code`, when there is one. -/
def u1_row (db : Connection α) (sql auth code : String) : Option (Row α) :=
  (db.ask sql #[.Text (Rs.bytes auth), .Text (Rs.bytes code)]).toOption.bind fun rows => rows[0]?

theorem u1_ask_row {T : Type} [Inhabited T] (db : Connection α) (sql auth code : String) (read : Row α → Except SqlError T) :
    (db.query_row sql #[.Text (Rs.bytes auth), .Text (Rs.bytes code)] read).toOption = (u1_row db sql auth code).bind fun row => (read row).toOption := by
  unfold Connection.query_row u1_row
  dsimp only [bind, Except.bind]
  cases db.ask sql #[.Text (Rs.bytes auth), .Text (Rs.bytes code)] with
  | error e => rfl
  | ok rows =>
    show (match rows[0]? with | some row => read row | none => throw SqlError.QueryReturnedNoRows).toOption = rows[0]?.bind _
    cases rows[0]? <;> rfl

/-- The unit of the first axis: the number in the first cell of the first row, nothing when there is no row or no number. -/
theorem u1_axis_to_radians (db : Connection α) (auth code : String) :
    axis_to_radians db auth code = (u1_row db "SELECT u.conv_factor\n             FROM geodetic_crs g\n             JOIN axis a\n               ON a.coordinate_system_auth_name = g.coordinate_system_auth_name\n              AND a.coordinate_system_code = g.coordinate_system_code\n              AND a.coordinate_system_order = 1\n             JOIN unit_of_measure u\n               ON u.auth_name = a.uom_auth_name\n              AND u.code = a.uom_code\n             WHERE g.auth_name = ?1 AND g.code = ?2" auth code).bind fun row => (row.get_real 0).toOption := u1_ask_row db _ auth code _

/-- The horizontal part of a compound CRS: the registry and the code in the first two cells of the first row, the code read by `cell_code`; nothing when one of them cannot be read. -/
theorem u1_compound_horizontal (db : Connection α) (auth code : String) (r : String × String) :
    compound_horizontal db auth code = some r ↔ ∃ row, u1_row db "SELECT horiz_crs_auth_name, horiz_crs_code\n         FROM compound_crs WHERE auth_name = ?1 AND code = ?2" auth code = some row ∧ row.get_text 0 = .ok r.1 ∧ cell_code row 1 = .ok r.2 := by
  unfold compound_horizontal
  rw [u1_ask_row, Option.bind_eq_some_iff]
  refine exists_congr fun row => and_congr_right fun _ => ?_
  obtain ⟨a, c⟩ := r
  dsimp only [bind, Except.bind]
  cases row.get_text 0 with
  | error e => simp [Except.toOption]
  | ok x => cases cell_code row 1 <;> simp [Except.toOption, pure, Except.pure]

/-- A datum is dynamic exactly when the first row holds a reference epoch: a cell that is there, that can be read, and that is not empty. -/
theorem u1_datum_is_dynamic (db : Connection α) (auth code : String) :
    datum_is_dynamic db auth code = true ↔ ∃ row epoch, u1_row db "SELECT d.frame_reference_epoch\n         FROM geodetic_crs g\n         JOIN geodetic_datum d\n           ON d.auth_name = g.datum_auth_name AND d.code = g.datum_code\n         WHERE g.auth_name = ?1 AND g.code = ?2" auth code = some row ∧ row.get_real_opt 0 = .ok (some epoch) := by
  unfold datum_is_dynamic
  rw [u1_ask_row]
  cases u1_row db "SELECT d.frame_reference_epoch\n         FROM geodetic_crs g\n         JOIN geodetic_datum d\n           ON d.auth_name = g.datum_auth_name AND d.code = g.datum_code\n         WHERE g.auth_name = ?1 AND g.code = ?2" auth code with
  | none => simp
  | some row =>
    cases h : row.get_real_opt 0 with
    | error e => simp [Except.toOption, h]
    | ok o => cases o <;> simp [Except.toOption, h]

/-- The first axis is called north or south exactly when the first row holds a text that starts with `north` or `south`, whatever its case. -/
theorem u1_first_axis (db : Connection α) (auth code : String) :
    first_axis_north_or_south db auth code = true ↔ ∃ row text, u1_row db "SELECT a.orientation\n         FROM axis a\n         JOIN (SELECT coordinate_system_auth_name AS auth, coordinate_system_code AS code\n                 FROM geodetic_crs WHERE auth_name = ?1 AND code = ?2\n               UNION ALL\n               SELECT coordinate_system_auth_name, coordinate_system_code\n                 FROM projected_crs WHERE auth_name = ?1 AND code = ?2) cs\n           ON a.coordinate_system_auth_name = cs.auth\n          AND a.coordinate_system_code = cs.code\n         WHERE a.coordinate_system_order = 1" auth code = some row ∧ row.get_text 0 = .ok text ∧
      ("north".toList <+: (Rs.lower text).toList ∨ "south".toList <+: (Rs.lower text).toList) := by
  have p : ∀ s t : String, Rs.startsWith t (Rs.pStr s) = true ↔ s.toList <+: t.toList := by
    intro s t
    unfold Rs.startsWith Rs.pStr
    rw [← List.isPrefixOf_iff_prefix]
    cases s.toList.isPrefixOf t.toList <;> simp
  unfold first_axis_north_or_south
  rw [u1_ask_row]
  cases u1_row db "SELECT a.orientation\n         FROM axis a\n         JOIN (SELECT coordinate_system_auth_name AS auth, coordinate_system_code AS code\n                 FROM geodetic_crs WHERE auth_name = ?1 AND code = ?2\n               UNION ALL\n               SELECT coordinate_system_auth_name, coordinate_system_code\n                 FROM projected_crs WHERE auth_name = ?1 AND code = ?2) cs\n           ON a.coordinate_system_auth_name = cs.auth\n          AND a.coordinate_system_code = cs.code\n         WHERE a.coordinate_system_order = 1" auth code with
  | none => simp
  | some row =>
    cases h : row.get_text 0 with
    | error e => simp [Except.toOption, h]
    | ok t => simp [Except.toOption, h, p]

/-- What a CRS of the database looks like, by its type. Geographic: angles, in degrees when the unit of the first axis is unknown or is the degree up to 1e-10, else in that unit. Projected: plain numbers, dynamic also when its base is. Compound: no layout, the axis order and the datum of its horizontal part, searched the same way; a chain longer than `n` ends with an unknown side. Any other type: no layout. -/
def u1_side (db : Connection α) : ℕ → String → String → String → Side α
  | 0, _, _, _ => ⟨.Other, false, false⟩
  | n + 1, auth, code, kind =>
    if Rs.startsWith kind (Rs.pStr "geographic") then
      ⟨(match axis_to_radians db auth code with
        | some factor => if Num.abs (factor - (Num.pi : α) / (180.0 : α)) ≥ (1.0e-10 : α) then .AngularLongLat (factor * ((180.0 : α) / (Num.pi : α))) else .DegreeLongLat
        | none => .DegreeLongLat), datum_is_dynamic db auth code, first_axis_north_or_south db auth code⟩
    else if kind = "projected" then ⟨.Projected, datum_is_dynamic db auth code || projected_datum_dynamic db auth code, first_axis_north_or_south db auth code⟩
    else match (if kind = "compound" then (compound_horizontal db auth code).bind fun h => (query_type db h.1 h.2).toOption.map fun k => (h.1, h.2, k) else none) with
      | some (a, c, k) => ⟨.Other, (u1_side db n a c k).dynamic, (u1_side db n a c k).lat_first⟩
      | none => ⟨.Other, datum_is_dynamic db auth code, first_axis_north_or_south db auth code⟩

theorem u1_type_once (rec' : Catalog α → Connection α → String → String → String → Int → Side α) (self : Catalog α) (db : Connection α) (n : ℕ) (d : Int)
    (hd : (n : ℤ) + d = 5) (h : ∀ a c k, rec' self db a c k (d + 1) = u1_side db (n - 1) a c k) (auth code kind : String) :
    Catalog.layout_of_type.once rec' self db auth code kind d = u1_side db n auth code kind := by
  unfold Catalog.layout_of_type.once
  cases n with
  | zero => rw [ite_eq_left (by omega)]; rfl
  | succ n =>
    rw [ite_eq_right (by push_cast at hd; omega)]
    unfold u1_side
    dsimp only
    by_cases h1 : Rs.startsWith kind (Rs.pStr "geographic") = true
    · rw [ite_eq_left h1, ite_eq_left h1]
      cases axis_to_radians db auth code <;> rfl
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : kind = "projected"
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h3 : kind = "compound"
    · rw [ite_eq_left h3, ite_eq_left h3]
      cases compound_horizontal db auth code with
      | none => rfl
      | some p =>
        obtain ⟨a, c⟩ := p
        dsimp only [Option.bind]
        cases query_type db a c with
        | error e => rfl
        | ok k =>
          dsimp only [Except.toOption, Option.map]
          rw [h]; rfl
    · rw [ite_eq_right h3, ite_eq_right h3]; rfl

theorem u1_type_deep (self : Catalog α) (db : Connection α) (m : ℕ) : ∀ (n : ℕ) (d : Int) (auth code kind : String), (n : ℤ) + d = 5 → n < m →
    Catalog.layout_of_type.deep m self db auth code kind d = u1_side db n auth code kind := by
  induction m with
  | zero => intro n d _ _ _ _ h; omega
  | succ m ih =>
    intro n d auth code kind hd hm
    unfold Catalog.layout_of_type.deep
    cases n with
    | zero =>
      unfold Catalog.layout_of_type.once
      rw [ite_eq_left (by omega)]; rfl
    | succ n => exact u1_type_once _ self db (n + 1) d hd (fun a c k => ih n (d + 1) a c k (by push_cast at hd; omega) (by omega)) auth code kind

/-- The search of `layout_of_type` from the depth 0 to 5 is `u1_side`: at most five CRS deep, never stopped by the bound of the model. -/
theorem u1_layout_of_type (self : Catalog α) (db : Connection α) (auth code kind : String) (n : ℕ) (h : n ≤ 5) :
    self.layout_of_type db auth code kind (5 - n) = u1_side db n auth code kind := by
  unfold Catalog.layout_of_type
  cases n with
  | zero => unfold Catalog.layout_of_type.once; rw [ite_eq_left (by norm_num)]; rfl
  | succ n =>
    refine u1_type_once _ self db (n + 1) _ (by ring) (fun a c k => ?_) auth code kind
    exact u1_type_deep self db Rs.loopFuel n _ a c k (by push_cast; ring) (by unfold Rs.loopFuel; omega)

theorem u1_layout_of_type_0 (self : Catalog α) (db : Connection α) (auth code kind : String) :
    self.layout_of_type db auth code kind 0 = u1_side db 5 auth code kind := u1_layout_of_type self db auth code kind 5 le_rfl

/-- `registry:code`: the side of its row in the database, by its type; an unknown side when the database is not open or has no such CRS. -/
theorem u1_authority (self : Catalog α) (auth code : String) : self.authority auth code = (match self.db with
    | none => ⟨.Other, false, false⟩
    | some db => match query_type db auth code with
      | .error _ => ⟨.Other, false, false⟩
      | .ok kind => u1_side db 5 auth code kind) := by
  unfold Catalog.authority
  cases self.db with
  | none => rfl
  | some db =>
    dsimp only
    cases query_type db auth code with
    | error e => rfl
    | ok kind => exact u1_layout_of_type_0 self db auth code kind

/-- A name: the CRS of that name in the registry EPSG when there is one, else the one of any registry; an unknown side for an empty name, a database that is not open, or a name that is nowhere. -/
theorem u1_by_name (self : Catalog α) (name : String) : self.by_name name = (if name = "" then ⟨.Other, false, false⟩ else match self.db with
    | none => ⟨.Other, false, false⟩
    | some db => match named_row db "SELECT code, type FROM crs_view WHERE auth_name = 'EPSG' AND name = ?1 AND deprecated = 0 ORDER BY code" name with
      | some (code, kind) => u1_side db 5 "EPSG" (toString code) kind
      | none => match named_any db name with
        | some (auth, code, kind) => u1_side db 5 auth (toString code) kind
        | none => ⟨.Other, false, false⟩) := by
  unfold Catalog.by_name
  by_cases h : name = ""
  · subst h; rfl
  rw [ite_eq_right (by simpa using h), ite_eq_right h]
  cases self.db with
  | none => rfl
  | some db =>
    dsimp only
    cases named_row db "SELECT code, type FROM crs_view WHERE auth_name = 'EPSG' AND name = ?1 AND deprecated = 0 ORDER BY code" name with
    | some p => exact u1_layout_of_type_0 self db "EPSG" _ _
    | none =>
      dsimp only
      cases named_any db name with
      | some p => exact u1_layout_of_type_0 self db _ _ _
      | none => rfl

/-- What `fold_named` holds after `n` rows: nothing when none of them could be read, else one of them, whose rank is the smallest and which is the first of that rank. -/
def U1Best (rows : Array (Except SqlError (String × Int × String))) (n : ℕ) (best : Option (String × Int × String)) : Prop :=
  match best with
  | none => ∀ j r, j < n → rows[j]? ≠ some (.ok r)
  | some b => ∃ i, i < n ∧ rows[i]? = some (.ok b) ∧
      ∀ j r, j < n → rows[j]? = some (.ok r) → rank (α := α) b.2.2 ≤ rank (α := α) r.2.2 ∧ (j < i → rank (α := α) b.2.2 < rank (α := α) r.2.2)

/-- Of the rows found for a name, the answer is one that could be read, with the smallest rank of its type (geographic 2D, geographic 3D, geocentric, projected, compound, any other), and the first of that rank; there is none exactly when no row could be read. -/
theorem u1_fold_named (rows : Array (Except SqlError (String × Int × String))) : U1Best (α := α) rows rows.size (fold_named (α := α) rows) := by
  unfold fold_named
  refine array_inv rows _ _ (fun n best => U1Best (α := α) rows n best) (fun r => U1Best (α := α) rows rows.size r) ?_ (fun _ h => h) ?_
  · intro j r h; omega
  · intro i hi best hb
    right
    have ei : rows[i]? = some rows[i] := Array.getElem?_eq_getElem hi
    cases hr : rows[i] with
    | error e =>
      refine ⟨best, rfl, ?_⟩
      rw [hr] at ei
      cases best with
      | none =>
        intro j r hj h
        by_cases q : j = i
        · subst q; rw [ei] at h; cases h
        · exact hb j r (by omega) h
      | some b =>
        obtain ⟨k, k1, k2, k3⟩ := hb
        refine ⟨k, by omega, k2, fun j r hj h => ?_⟩
        by_cases q : j = i
        · subst q; rw [ei] at h; cases h
        · exact k3 j r (by omega) h
    | ok row =>
      rw [hr] at ei
      cases best with
      | none =>
        refine ⟨some row, rfl, i, by omega, ei, fun j r hj h => ?_⟩
        by_cases q : j = i
        · subst q; rw [ei] at h; cases h; exact ⟨le_rfl, fun h => by omega⟩
        · exact absurd h (hb j r (by omega))
      | some b =>
        obtain ⟨k, k1, k2, k3⟩ := hb
        by_cases c : rank (α := α) b.2.2 ≤ rank (α := α) row.2.2
        · refine ⟨some b, ?_, k, by omega, k2, fun j r hj h => ?_⟩
          · dsimp only; rw [ite_eq_left c]; rfl
          · by_cases q : j = i
            · subst q; rw [ei] at h; cases h; exact ⟨c, fun h => by omega⟩
            · exact k3 j r (by omega) h
        · refine ⟨some row, ?_, i, by omega, ei, fun j r hj h => ?_⟩
          · dsimp only; rw [ite_eq_right c]; rfl
          · by_cases q : j = i
            · subst q; rw [ei] at h; cases h; exact ⟨le_rfl, fun h => by omega⟩
            · have := (k3 j r (by omega) h).1
              exact ⟨by omega, fun _ => by omega⟩

end ProjModel.U1Layout
