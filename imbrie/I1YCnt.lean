import imbrie.I1ZRoster
import imbrie.PrefixInventoryGeometry

/-! # I1YCnt · masses of syntactic weights and the attachment bound (stage Y-3, part 1)

Round `i1c`, worker Z2. Log `I1Y_log.md` §3. The count (P1′) of `rule_spec.md` 1.3.3 / BT §6 for the
roster's **syntactic weights**, written as a through-site count (as `Prefix.Inventory` does for
amplitudes, `PrefixInventoryAttach.lean`): the mass at grade `p` through the site `z`,
`wz p z x = α_x` if `deg x = p` and `z` is in the visit of `x`, else `0`, in `ℝ≥0∞` (so that infinite
families need no summability), summed over lists (`lm`) and families (`fm`).

* `att1_le` (one attachment, linear in the seed): the mass of the brackets `[g, y]`, `g` in a
  list `gs` of short generators of degree `j`, is at most
  `2 (m_gs(j, z) · Σ_{|z'−z| ≤ p} m_y(p−j, z') + Σ_{|z'−z| ≤ p} m_gs(j, z') · m_y(p−j, z))`:
  `[g, y]` visits `z` iff `g` or `y` does (they touch), and then the other one starts within `p` of
  `z` (the hull has length `≤ p`, both are short). This is `Prefix.Inventory.attach_bound` with
  weights for amplitudes, kept linear in the seed so that it can be summed over families.
* `lay_le` (`m` attachments, any family of seeds): the mass of the depth-`m` words is at most
  `(4(2p+1) G)^m · X(p − m j)` if every site sees generator mass `≤ G` at degree `j` and seed mass
  `≤ X(q)` at degree `q`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical ENNReal

namespace I1YCnt

open ImbrieModel I1ZRoster
open Birth.Geometry (Ival)
open ImbrieModel.Prefix.Inventory (hull_len hull_covers)

variable {L : ℕ}

/-! ## Masses -/

/-- The weight of a roster term at grade `p` through the site `z`. -/
def wz (p : ℕ) (z : ℤ) (x : RT L) : ℝ≥0∞ :=
  if x.deg = p ∧ x.visit.Mem z then ENNReal.ofReal (x.wt : ℝ) else 0

/-- Mass of a list at grade `p` through `z`. -/
def lm (xs : List (RT L)) (p : ℕ) (z : ℤ) : ℝ≥0∞ := (xs.map (wz p z)).sum

/-- Mass of a family at grade `p` through `z`. -/
def fm (F : RFam L) (p : ℕ) (z : ℤ) : ℝ≥0∞ := ∑' i, wz p z (F.term i)

/-- The window `[z − d, z + d]`. -/
def win (d : ℕ) (z : ℤ) : Finset ℤ := Finset.Icc (z - d) (z + d)

/-- The mass of `x` at the sites of the window. -/
def nb (d q : ℕ) (z : ℤ) (x : RT L) : ℝ≥0∞ := ∑ z' ∈ win d z, wz q z' x

/-- Short: the visit has at most as many sites as the degree (BT 4.3). -/
def Shrt (x : RT L) : Prop := x.visit.len ≤ x.deg

theorem lm_cons (x : RT L) (xs : List (RT L)) (p : ℕ) (z : ℤ) :
    lm (x :: xs) p z = wz p z x + lm xs p z := by simp [lm]

theorem lm_append (xs ys : List (RT L)) (p : ℕ) (z : ℤ) :
    lm (xs ++ ys) p z = lm xs p z + lm ys p z := by simp [lm]

theorem lm_flatMap {α : Type*} (as : List α) (f : α → List (RT L)) (p : ℕ) (z : ℤ) :
    lm (as.flatMap f) p z = (as.map fun a => lm (f a) p z).sum := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, lm_append, ih]

theorem lm_single (x : RT L) (p : ℕ) (z : ℤ) : lm [x] p z = wz p z x := by simp [lm]

theorem fm_ofList (xs : List (RT L)) (p : ℕ) (z : ℤ) : fm (RFam.ofList xs) p z = lm xs p z := by
  unfold fm lm RFam.ofList
  rw [tsum_fintype]
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem xs (wz p z)

theorem fm_add (F G : RFam L) (p : ℕ) (z : ℤ) : fm (F.add G) p z = fm F p z + fm G p z := by
  unfold fm RFam.add
  exact Summable.tsum_sum ENNReal.summable ENNReal.summable

theorem wz_scale {c : ℚ} (hc : 0 ≤ c) (x : RT L) (p : ℕ) (z : ℤ) :
    wz p z (rScale c x) = ENNReal.ofReal (c : ℝ) * wz p z x := by
  unfold wz rScale
  split_ifs with h
  · push_cast
    rw [ENNReal.ofReal_mul (by exact_mod_cast hc)]
  · simp

theorem lm_scale {c : ℚ} (hc : 0 ≤ c) (xs : List (RT L)) (p : ℕ) (z : ℤ) :
    lm (xs.map (rScale c)) p z = ENNReal.ofReal (c : ℝ) * lm xs p z := by
  induction xs with
  | nil => simp [lm]
  | cons x xs ih => rw [List.map_cons, lm_cons, lm_cons, ih, wz_scale hc, mul_add]

theorem lm_partition (xs : List (RT L)) (f : RT L → Bool) (p : ℕ) (z : ℤ) :
    lm (xs.filter f) p z + lm (xs.filter fun x => !f x) p z = lm xs p z := by
  induction xs with
  | nil => simp [lm]
  | cons x xs ih =>
    by_cases hx : f x = true
    · rw [List.filter_cons_of_pos hx, List.filter_cons_of_neg (by simp [hx]), lm_cons, lm_cons,
        add_assoc, ih]
    · rw [List.filter_cons_of_neg hx, List.filter_cons_of_pos (by simpa using hx), lm_cons, lm_cons,
        ← ih]
      ring

/-! ## Sums of lists -/

theorem list_sum_comm {α β : Type*} (as : List α) (bs : List β) (f : α → β → ℝ≥0∞) :
    (as.map fun a => (bs.map (f a)).sum).sum = (bs.map fun b => (as.map fun a => f a b).sum).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← List.sum_map_add]

theorem list_sum_mono {α : Type*} (as : List α) {f g : α → ℝ≥0∞} (h : ∀ a ∈ as, f a ≤ g a) :
    (as.map f).sum ≤ (as.map g).sum := by
  induction as with
  | nil => exact le_rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem list_sum_mul_left {α : Type*} (as : List α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    (as.map fun a => c * f a).sum = c * (as.map f).sum := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih, mul_add]

/-! ## One attachment -/

theorem children_single (g y : RT L) :
    rChildren g [y] = if rJoins g.visit y.visit then [rBracket g y] else [] := by
  simp [rChildren]

theorem lm_children (g : RT L) (ys : List (RT L)) (p : ℕ) (z : ℤ) :
    lm (rChildren g ys) p z = (ys.map fun y => lm (rChildren g [y]) p z).sum := by
  unfold rChildren
  rw [lm_flatMap]
  congr 1
  apply List.map_congr_left
  intro y _
  simp [List.flatMap_cons]

/-- The words of one attachment of `gs` to one seed `y`. -/
def att1 (gs : List (RT L)) (y : RT L) (p : ℕ) (z : ℤ) : ℝ≥0∞ :=
  (gs.map fun g => lm (rChildren g [y]) p z).sum

theorem lm_layer_succ (gs xs : List (RT L)) (m p : ℕ) (z : ℤ) :
    lm (rLayer gs xs (m + 1)) p z = ((rLayer gs xs m).map fun y => att1 gs y p z).sum := by
  show lm (gs.flatMap fun g => rChildren g (rLayer gs xs m)) p z = _
  rw [lm_flatMap]
  rw [show (fun g => lm (rChildren g (rLayer gs xs m)) p z) =
      (fun g => ((rLayer gs xs m).map fun y => lm (rChildren g [y]) p z).sum) from
    funext fun g => lm_children g _ p z]
  unfold att1
  exact list_sum_comm gs (rLayer gs xs m) (fun g y => lm (rChildren g [y]) p z)

theorem mem_win {d : ℕ} {z z' : ℤ} (h1 : z - d ≤ z') (h2 : z' ≤ z + d) : z' ∈ win d z :=
  Finset.mem_Icc.mpr ⟨h1, h2⟩

theorem wz_le_nb {d q : ℕ} {z : ℤ} {x : RT L} (hq : x.deg = q) (h1 : z - d ≤ x.visit.lo)
    (h2 : x.visit.lo ≤ z + d) : ENNReal.ofReal (x.wt : ℝ) ≤ nb d q z x := by
  have hmem : x.visit.Mem x.visit.lo := ⟨le_rfl, by simp [Ival.hi]⟩
  have : wz q x.visit.lo x = ENNReal.ofReal (x.wt : ℝ) := by simp [wz, hq, hmem]
  rw [← this]
  exact Finset.single_le_sum (f := fun z' => wz q z' x) (fun _ _ => zero_le) (mem_win h1 h2)

/-- **One bracket**: `[g, y]` through `z` costs `2 α_g α_y` and is charged to `g` through `z` with
`y` nearby, or to `y` through `z` with `g` nearby. -/
theorem br_le {g y : RT L} {j p : ℕ} {z : ℤ} (hgd : g.deg = j) (hg : Shrt g) (hy : Shrt y)
    (hgw : 0 ≤ g.wt) :
    lm (rChildren g [y]) p z ≤ 2 * (wz j z g * nb p (p - j) z y + nb p j z g * wz (p - j) z y) := by
  rw [children_single]
  split_ifs with hJ
  · rw [lm_single]
    by_cases hp : (rBracket g y).deg = p ∧ (rBracket g y).visit.Mem z
    · have hwz : wz p z (rBracket g y) = ENNReal.ofReal (((rBracket g y).wt : ℚ) : ℝ) := by
        simp [wz, hp]
      rw [hwz]
      obtain ⟨hdeg, hmem⟩ := hp
      have hdeg' : g.deg + y.deg = p := hdeg
      have hjoin : Prefix.Joins g.visit y.visit := by simpa [rJoins, Prefix.Joins] using hJ
      have hlen := (hull_len _ _ hjoin).trans (Nat.add_le_add hg hy)
      have hmem' : (g.visit.hull y.visit).Mem z := hmem
      have hyd : y.deg = p - j := by omega
      have hw : ENNReal.ofReal (((rBracket g y).wt : ℚ) : ℝ) =
          2 * (ENNReal.ofReal (g.wt : ℝ) * ENNReal.ofReal (y.wt : ℝ)) := by
        show ENNReal.ofReal (((2 * g.wt * y.wt : ℚ)) : ℝ) = _
        have hg0 : (0 : ℝ) ≤ (g.wt : ℝ) := by exact_mod_cast hgw
        push_cast
        rw [mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hg0]
        simp
      rw [hw]
      have hyl := Birth.Geometry.Ival.right_le_hull g.visit y.visit
      have hgl := Birth.Geometry.Ival.left_le_hull g.visit y.visit
      rcases hull_covers _ _ hjoin hmem' with hz | hz
      · -- `g` through `z`, `y` nearby
        have hgz : wz j z g = ENNReal.ofReal (g.wt : ℝ) := by simp [wz, hgd, hz]
        have hnb : ENNReal.ofReal (y.wt : ℝ) ≤ nb p (p - j) z y := by
          apply wz_le_nb hyd
          · obtain ⟨a, b⟩ := hyl
            unfold Ival.Mem at hmem'
            simp only [Ival.hull, Ival.ofEnds, Ival.len, Ival.hi] at *
            omega
          · obtain ⟨a, b⟩ := hyl
            unfold Ival.Mem at hmem'
            simp only [Ival.hull, Ival.ofEnds, Ival.len, Ival.hi] at *
            omega
        rw [hgz]
        calc 2 * (ENNReal.ofReal (g.wt : ℝ) * ENNReal.ofReal (y.wt : ℝ))
            ≤ 2 * (ENNReal.ofReal (g.wt : ℝ) * nb p (p - j) z y) := by gcongr
          _ ≤ _ := by gcongr; exact le_self_add
      · -- `y` through `z`, `g` nearby
        have hyz : wz (p - j) z y = ENNReal.ofReal (y.wt : ℝ) := by simp [wz, hyd, hz]
        have hnb : ENNReal.ofReal (g.wt : ℝ) ≤ nb p j z g := by
          apply wz_le_nb hgd
          · obtain ⟨a, b⟩ := hgl
            unfold Ival.Mem at hmem'
            simp only [Ival.hull, Ival.ofEnds, Ival.len, Ival.hi] at *
            omega
          · obtain ⟨a, b⟩ := hgl
            unfold Ival.Mem at hmem'
            simp only [Ival.hull, Ival.ofEnds, Ival.len, Ival.hi] at *
            omega
        rw [hyz]
        calc 2 * (ENNReal.ofReal (g.wt : ℝ) * ENNReal.ofReal (y.wt : ℝ))
            ≤ 2 * (nb p j z g * ENNReal.ofReal (y.wt : ℝ)) := by gcongr
          _ ≤ _ := by gcongr; exact le_add_self
    · have : wz p z (rBracket g y) = 0 := by simp [wz, hp]
      rw [this]; exact zero_le
  · simp [lm]

/-- A list of short generators of degree `j` with nonnegative weights. -/
def GenOK (j : ℕ) (gs : List (RT L)) : Prop := ∀ g ∈ gs, g.deg = j ∧ Shrt g ∧ 0 ≤ g.wt

theorem list_sum_mul_right {α : Type*} (as : List α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    (as.map fun a => f a * c).sum = (as.map f).sum * c := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih, add_mul]

theorem list_sum_finset_comm {α β : Type*} (as : List α) (s : Finset β) (f : α → β → ℝ≥0∞) :
    (as.map fun a => ∑ b ∈ s, f a b).sum = ∑ b ∈ s, (as.map fun a => f a b).sum := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih, Finset.sum_add_distrib]

/-- **One attachment, linear in the seed.** -/
theorem att1_le {j : ℕ} {gs : List (RT L)} (hgs : GenOK j gs) {y : RT L} (hy : Shrt y)
    (p : ℕ) (z : ℤ) :
    att1 gs y p z ≤ 2 * (lm gs j z * nb p (p - j) z y +
      (∑ z' ∈ win p z, lm gs j z') * wz (p - j) z y) := by
  unfold att1
  have h1 : ∀ g ∈ gs, lm (rChildren g [y]) p z ≤
      2 * (wz j z g * nb p (p - j) z y + nb p j z g * wz (p - j) z y) :=
    fun g hg => br_le (hgs g hg).1 (hgs g hg).2.1 hy (hgs g hg).2.2
  refine (list_sum_mono gs h1).trans (le_of_eq ?_)
  rw [list_sum_mul_left, List.sum_map_add, list_sum_mul_right, list_sum_mul_right]
  congr 3
  unfold nb lm
  exact list_sum_finset_comm gs (win p z) (fun g z' => wz j z' g)

/-! ## Words of a family of seeds -/

theorem shrt_bracket {g y : RT L} (hg : Shrt g) (hy : Shrt y) (hJ : rJoins g.visit y.visit = true) :
    Shrt (rBracket g y) := by
  have hjoin : Prefix.Joins g.visit y.visit := by simpa [rJoins, Prefix.Joins] using hJ
  exact (hull_len _ _ hjoin).trans (Nat.add_le_add hg hy)

theorem layer_facts {j : ℕ} {gs : List (RT L)} (hgs : GenOK j gs) {x : RT L} (hx : Shrt x)
    (m : ℕ) : ∀ y ∈ rLayer gs [x] m, Shrt y ∧ y.deg = x.deg + m * j := by
  induction m with
  | zero =>
    intro y hy
    rw [show rLayer gs [x] 0 = [x] from rfl, List.mem_singleton] at hy
    subst hy
    exact ⟨hx, by simp⟩
  | succ m ih =>
    intro y hy
    obtain ⟨g, hg, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨y', hy', hy⟩ := List.mem_flatMap.mp hy
    split at hy
    · rename_i hJ
      obtain rfl := List.mem_singleton.mp hy
      obtain ⟨hs, hd⟩ := ih y' hy'
      refine ⟨shrt_bracket (hgs g hg).2.1 hs hJ, ?_⟩
      show g.deg + y'.deg = x.deg + (m + 1) * j
      rw [(hgs g hg).1, hd]
      ring
    · simp at hy

theorem shrt_pos {x : RT L} (hx : Shrt x) : 1 ≤ x.deg := by
  have : 1 ≤ x.visit.len := by unfold Ival.len; omega
  exact this.trans hx

/-- The depth-`m` words of the seeds of a family. -/
def lay (gs : List (RT L)) (X : RFam L) (m : ℕ) : RFam L :=
  ⟨Σ i : X.idx, Fin (rLayer gs [X.term i] m).length, fun x => (rLayer gs [X.term x.1] m).get x.2⟩

theorem fm_lay (gs : List (RT L)) (X : RFam L) (m p : ℕ) (z : ℤ) :
    fm (lay gs X m) p z = ∑' i, lm (rLayer gs [X.term i] m) p z := by
  unfold fm lay
  rw [ENNReal.tsum_sigma']
  congr 1
  funext i
  rw [tsum_fintype]
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem _ (wz p z)

theorem fm_lay_zero (gs : List (RT L)) (X : RFam L) (p : ℕ) (z : ℤ) :
    fm (lay gs X 0) p z = fm X p z := by
  rw [fm_lay]
  unfold fm
  congr 1
  funext i
  exact lm_single _ p z

/-- No word of depth `m` has a grade `≤ m j`. -/
theorem fm_lay_low {j : ℕ} {gs : List (RT L)} (hgs : GenOK j gs) {X : RFam L}
    (hX : ∀ i, Shrt (X.term i)) {m p : ℕ} (hp : p ≤ m * j) (z : ℤ) : fm (lay gs X m) p z = 0 := by
  rw [fm_lay]
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  unfold lm
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  obtain ⟨-, hd⟩ := layer_facts hgs (hX i) m y hy
  have := shrt_pos (hX i)
  simp only [wz]
  split_ifs with h
  · exact absurd h.1 (by omega)
  · rfl

theorem nb_sum (L' : List (RT L)) (d q : ℕ) (z : ℤ) :
    (L'.map fun y => nb d q z y).sum = ∑ z' ∈ win d z, lm L' q z' := by
  unfold nb lm
  exact list_sum_finset_comm L' (win d z) (fun y z' => wz q z' y)

theorem card_win (d : ℕ) (z : ℤ) : (win d z).card = 2 * d + 1 := by
  unfold win
  rw [Int.card_Icc]
  omega

theorem sum_win_le (d : ℕ) (z : ℤ) {f : ℤ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ z', f z' ≤ c) :
    ∑ z' ∈ win d z, f z' ≤ (2 * d + 1) * c := by
  calc ∑ z' ∈ win d z, f z' ≤ ∑ _z' ∈ win d z, c := Finset.sum_le_sum fun z' _ => h z'
    _ = (2 * d + 1) * c := by
      rw [Finset.sum_const, card_win, nsmul_eq_mul]
      push_cast; ring

/-- **One more attachment on a family of seeds.** -/
theorem lay_succ_le {j : ℕ} {gs : List (RT L)} (hgs : GenOK j gs) {X : RFam L}
    (hX : ∀ i, Shrt (X.term i)) (m p : ℕ) (z : ℤ) :
    fm (lay gs X (m + 1)) p z ≤ 2 * (lm gs j z * ∑ z' ∈ win p z, fm (lay gs X m) (p - j) z' +
      (∑ z' ∈ win p z, lm gs j z') * fm (lay gs X m) (p - j) z) := by
  have key : ∀ i, lm (rLayer gs [X.term i] (m + 1)) p z ≤
      2 * (lm gs j z * ∑ z' ∈ win p z, lm (rLayer gs [X.term i] m) (p - j) z' +
        (∑ z' ∈ win p z, lm gs j z') * lm (rLayer gs [X.term i] m) (p - j) z) := by
    intro i
    rw [lm_layer_succ]
    calc ((rLayer gs [X.term i] m).map fun y => att1 gs y p z).sum
        ≤ ((rLayer gs [X.term i] m).map fun y => 2 * (lm gs j z * nb p (p - j) z y +
            (∑ z' ∈ win p z, lm gs j z') * wz (p - j) z y)).sum :=
          list_sum_mono _ fun y hy => att1_le hgs (layer_facts hgs (hX i) m y hy).1 p z
      _ = _ := by
          rw [list_sum_mul_left, List.sum_map_add, list_sum_mul_left, list_sum_mul_left, nb_sum]
          rfl
  rw [fm_lay, fm_lay]
  calc ∑' i, lm (rLayer gs [X.term i] (m + 1)) p z
      ≤ ∑' i, 2 * (lm gs j z * ∑ z' ∈ win p z, lm (rLayer gs [X.term i] m) (p - j) z' +
          (∑ z' ∈ win p z, lm gs j z') * lm (rLayer gs [X.term i] m) (p - j) z) :=
        ENNReal.tsum_le_tsum key
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        congr 3
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        congr 1
        funext z'
        rw [fm_lay]

/-- **The depth-`m` words of a family of seeds** (`m` attachments of generators of degree `j`):
mass `≤ (4(2p+1) G)^m X(p − m j)`. -/
theorem lay_le {j : ℕ} {gs : List (RT L)} (hgs : GenOK j gs) {X : RFam L}
    (hX : ∀ i, Shrt (X.term i)) {G : ℝ≥0∞} (hG : ∀ z, lm gs j z ≤ G) {Xb : ℕ → ℝ≥0∞}
    (hXb : ∀ q z, fm X q z ≤ Xb q) :
    ∀ m p z, fm (lay gs X m) p z ≤ (4 * (2 * p + 1) * G) ^ m * Xb (p - m * j) := by
  intro m
  induction m with
  | zero =>
    intro p z
    rw [fm_lay_zero, pow_zero, one_mul, Nat.zero_mul, Nat.sub_zero]
    exact hXb p z
  | succ m ih =>
    intro p z
    refine (lay_succ_le hgs hX m p z).trans ?_
    have hY : ∀ z', fm (lay gs X m) (p - j) z' ≤ (4 * (2 * ((p - j : ℕ) : ℝ≥0∞) + 1) * G) ^ m *
        Xb (p - j - m * j) := fun z' => ih (p - j) z'
    have hmono : (4 * (2 * ((p - j : ℕ) : ℝ≥0∞) + 1) * G) ^ m ≤ (4 * (2 * (p : ℝ≥0∞) + 1) * G) ^ m := by
      gcongr
      exact_mod_cast Nat.sub_le p j
    have hidx : p - j - m * j = p - (m + 1) * j := by
      rw [Nat.sub_sub]; congr 1; ring
    set Y := (4 * (2 * (p : ℝ≥0∞) + 1) * G) ^ m * Xb (p - (m + 1) * j) with hYdef
    have hY' : ∀ z', fm (lay gs X m) (p - j) z' ≤ Y := by
      intro z'
      refine (hY z').trans ?_
      rw [hidx, hYdef]
      exact mul_le_mul_left hmono _
    have h1 := sum_win_le p z hY'
    have h2 := sum_win_le p z hG
    calc 2 * (lm gs j z * ∑ z' ∈ win p z, fm (lay gs X m) (p - j) z' +
          (∑ z' ∈ win p z, lm gs j z') * fm (lay gs X m) (p - j) z)
        ≤ 2 * (G * ((2 * p + 1) * Y) + ((2 * p + 1) * G) * Y) := by
          gcongr
          · exact hG z
          · exact hY' z
      _ = 4 * (2 * p + 1) * G * Y := by ring
      _ = (4 * (2 * (p : ℝ≥0∞) + 1) * G) ^ (m + 1) * Xb (p - (m + 1) * j) := by
          rw [hYdef, pow_succ]; ring

end I1YCnt
