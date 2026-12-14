import imbrie.QPBXTCCoincOrig
import imbrie.QPBXTCLinkF3
import imbrie.I1ZRoster
import imbrie.I1YRoster

/-! # QPBXTCFloorStart · the pending floor `PendFloorStmt` at `F3`, proved

Round QA (2026-12-08), log `QP_TCFLOOR_log.md`.

`PendFloor P Y` (`QPBXTCCoincOrig`) asks that every pending origin record (grade `= n_o`) has grade
`≥ 2` or weight `≤ D^{grade}`. It follows from the run invariant

  **`Low1 Y`**: every pending record of grade `≤ 1` weighs at most `1`,

with `D_{k−1} ≥ 1` and `(J0).pend` (grade `≥ 1`). `Low1` holds

* at the start `I1YDefs.startY` (`low1_startY`): the pending names are the members of the families
  of the prefix origins (`I1YRoster.yPrun`). A member of grade `≤ 1` is the depth-`0` member of the
  family of a grade-`1` origin: a soft letter (`rPinit`, weight `1`) or the off part of a hard
  leaf selected at stage `1` (`yPstep 1`, weight `oFlag · 1 ≤ 1`); depth-`m ≥ 1` members have grade
  `≥ 2` (generators have grade `j ≥ 1`), and the coefficients `1/m!`, `1/(m+1)!` are `≤ 1`;
* across the pass `gpassZ` (`low1_gpassZ`): old pending records are unchanged; every new one has
  grade `≥ 2` (`R_g`, `R`-words, (ZN) words: grade `≥ n_g ≥ a_k ≥ 2` at clock `k ≥ 1`;
  `q`-words: grade `≥ n_q + 1 ≥ 2`);
* across any step `GData.out` (`low1_out`): pending records are carried with grade and weight.

Headline: **`pendFloorStmt_F3 : PendFloorStmt γ`** for every `γ` in range, and with it
`treeLink_F3O_cres : CresConst → TreeLinkStmtCO (F3 P q) γ (2/3)`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QPBXTCLink

namespace QPBXTCFloor

open I1ZRoster I1YRoster

variable {L : ℕ}

/-! ## 1. The roster of the prefix origins -/

/-- A roster term is **good**: degree `≥ 1`, and weight `≤ 1` if its degree is `≤ 1`. -/
def Good (t : RT L) : Prop := 1 ≤ t.deg ∧ (t.deg ≤ 1 → t.wt ≤ 1)

/-- Words of depth `m` over generators of degree `≥ 1` gain `m` in degree. -/
theorem layer_deg {gs xs : List (RT L)} (hg : ∀ g ∈ gs, 1 ≤ g.deg) {d : ℕ}
    (hx : ∀ x ∈ xs, d ≤ x.deg) : ∀ m, ∀ z ∈ rLayer gs xs m, d + m ≤ z.deg
  | 0, z, hz => by simpa [rLayer] using hx z hz
  | m + 1, z, hz => by
    simp only [rLayer, List.mem_flatMap] at hz
    obtain ⟨g, hgm, hz⟩ := hz
    simp only [rChildren, List.mem_flatMap] at hz
    obtain ⟨y, hy, hz⟩ := hz
    split at hz
    · obtain rfl := List.mem_singleton.mp hz
      have h1 := layer_deg hg hx m y hy
      have h2 := hg g hgm
      simp only [rBracket]
      omega
    · simp at hz

theorem layer_zero {gs : List (RT L)} {t z : RT L} (hz : z ∈ rLayer gs [t] 0) : z = t := by
  simpa [rLayer] using hz

/-- A scaled member of `layer gs [t] m` (coefficient in `[0, 1]`) of a good `t` is good. -/
theorem good_scale_layer {gs : List (RT L)} (hg : ∀ g ∈ gs, 1 ≤ g.deg) {t : RT L} (ht : Good t)
    {c : ℚ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (m : ℕ) {z : RT L} (hz : z ∈ rLayer gs [t] m) :
    Good (rScale c z) := by
  have hd := layer_deg hg (d := t.deg) (xs := [t]) (by simp) m z hz
  have ht1 := ht.1
  refine ⟨by simp only [rScale]; omega, ?_⟩
  intro h1
  simp only [rScale] at h1 ⊢
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl := layer_zero hz
    have hw := ht.2 h1
    exact (mul_le_mul_of_nonneg_left hw hc0).trans ((mul_one c).le.trans hc1)
  · omega

theorem inv_fact_le_one (m : ℕ) : ((m.factorial : ℚ))⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m))

/-- **Every member of every family of the paper's prefix origins is good.** -/
theorem yPrun_good (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (L : ℕ) :
    ∀ k, ∀ p ∈ yPrun N mask o L k, ∀ i, Good (p.fam.term i) := by
  intro k
  induction k with
  | zero =>
    intro p hp i
    simp only [yPrun, rPinit, List.mem_map, List.mem_filter] at hp
    obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hp
    unfold rLeaves at hx
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hx
    have : (RFam.ofList [rLeaf y]).term i = rLeaf y := by
      show [rLeaf y].get i = rLeaf y
      obtain ⟨i, hi⟩ := i
      simp at hi; subst hi; rfl
    rw [this]
    exact ⟨le_rfl, fun _ => le_rfl⟩
  | succ k ih =>
    intro p hp i
    set s := yRun N mask o L k
    have hg : ∀ g ∈ yGens (k + 1) s, 1 ≤ g.deg := by
      intro g hg
      simp only [yGens, List.mem_map, List.mem_filter, rSelect, decide_eq_true_eq] at hg
      obtain ⟨x, ⟨-, hx⟩, rfl⟩ := hg
      simp only [yOff, rScale]; omega
    simp only [yPrun, yPstep, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨p0, hp0, rfl⟩ | ⟨x', hx', rfl⟩
    · -- an old origin, its family rotated
      obtain ⟨i0, m, l⟩ := i
      exact good_scale_layer hg (ih p0 hp0 i0) (by positivity) (inv_fact_le_one m) m
        (List.get_mem _ _)
    · -- a new origin `o_c` of stage `k + 1`
      obtain ⟨x, hx, rfl⟩ := hx'
      simp only [List.mem_filter, rSelect, decide_eq_true_eq] at hx
      obtain ⟨hxr, hxd⟩ := hx
      have hseed : Good (yOff x) := by
        refine ⟨by simp only [yOff, rScale]; omega, ?_⟩
        intro h1
        simp only [yOff, rScale] at h1 ⊢
        have hk0 : k = 0 := by omega
        subst hk0
        have hw : x.wt = 1 := by
          simp only [yRun, rInitial, List.mem_filter] at hxr
          obtain ⟨hl, -⟩ := hxr
          unfold rLeaves at hl
          obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hl
          rfl
        rw [hw]
        unfold oFlag; split_ifs <;> norm_num
      obtain ⟨m, l⟩ := i
      exact good_scale_layer hg hseed (by positivity) (inv_fact_le_one (m + 1)) m (List.get_mem _ _)

/-! ## 2. The invariant `Low1` -/

/-- **`Low1`**: every pending record of grade `≤ 1` weighs at most `1`. -/
def Low1 (Y : GState L) : Prop :=
  ∀ q : Y.st.pend.idx, (Y.st.pend.entry q).grade ≤ 1 → (Y.st.pend.entry q).weight ≤ 1

/-- **`Low1` at the start with the paper's roster.** -/
theorem low1_startY (P : Params) (n : Birth.Stage.Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)
    (par : PP.RegParams) (plus : MBL.Config L) :
    Low1 (I1YDefs.startY P n ω o L par plus) := by
  intro q hq
  have hm : (I1YDefs.sOrigsY P n ω o L).get q.1.1 ∈ I1YDefs.sOrigsY P n ω o L := List.get_mem _ _
  unfold I1YDefs.sOrigsY I1YDefs.yOrigs at hm
  have h := yPrun_good _ _ _ _ _ _ hm q.1.2.1
  have h3 := h.2 hq
  show (((I1ZDefs.pendRT (I1YDefs.sOrigsY P n ω o L) q.1).wt : ℚ) : ℝ) ≤ 1
  exact_mod_cast h3

/-- **`Low1` across any step**: pending records are carried with grade and weight. -/
theorem low1_out {Z : GState L} (g : GData Z) (h : Low1 Z) : Low1 g.out :=
  fun q hq => h q.1 hq

/-- **`Low1` across the (ZN) pass** at a clock `k ≥ 1`, with `(J0).pend`. -/
theorem low1_gpassZ (P : Params) (hP : P.Valid) {ω : Disorder} {o : ℤ} {Y : GState L}
    (hX : WellFormed P ω o Y.st) (hk : 1 ≤ Y.st.k) (h : Low1 Y) : Low1 (gpassZ P Y) := by
  have ha : 2 ≤ P.a Y.st.k := by
    have h1 := hP.one_le_a0
    have h2 : P.a 0 < P.a Y.st.k := hP.a_mono (by omega)
    omega
  have hsel : ∀ i ∈ Weak.sel P Y.st, 2 ≤ (Y.st.ord.entry i).grade := fun i hi =>
    le_trans ha (WeakA.mem_selSet_of_mem_sel P hi).1
  intro q hq
  obtain (q | i | w | w) | z :
      (Y.st.pend.idx ⊕ ({i // i ∈ Weak.sel P Y.st} ⊕ RWord P Y.st ⊕ QWord P Y.st)) ⊕
        ZWord P Y.st := q
  · exact h q hq
  · exact absurd hq (by have := hsel i.1 i.2; show ¬ (Y.st.ord.entry i.1).grade ≤ 1; omega)
  · exfalso
    have hs := hsel _ (rword_sel P Y.st w)
    have : (Y.st.ord.entry w.1.2.1.1.1.1).grade ≤ Weak.wGrade P Y.st w.1 := Nat.le_add_right _ _
    have hq' : Weak.wGrade P Y.st w.1 ≤ 1 := hq
    omega
  · exfalso
    have hs := (hX.j0.pend w.seed).2.1
    have h1 := QPBXTCCoinc.one_le_tGrade P hP (w.shells ⟨0, w.2.2.1⟩)
    have h2 := QPBXTCCoinc.tGrade_le_sum P w.shells ⟨0, w.2.2.1⟩
    have hq' : w.grade ≤ 1 := hq
    unfold QWord.grade at hq'
    omega
  · exfalso
    have hs := hsel _ z.seed_sel
    have hq' : z.grade ≤ 1 := hq
    unfold ZWord.grade at hq'
    omega

/-- **`Low1` along the (ZN) run** from a start with `Low1`, given `WellFormed` along the run and a
start clock `≥ 1`. -/
theorem low1_runStW (P : Params) (hP : P.Valid) (par : PP.RegParams) (D : Diag L)
    (gate : GateRule L) (Y0 : GState L) (R0 : PP.Reg) {ω : Disorder} {o : ℤ}
    (hX : ∀ j, WellFormed P ω o (runStW P par D gate Y0 R0 j).1.st) (hk : 1 ≤ Y0.st.k)
    (h0 : Low1 Y0) : ∀ j, Low1 (runStW P par D gate Y0 R0 j).1 := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    show Low1 (safeDataZ P par D gate (runStW P par D gate Y0 R0 j).1
      (runStW P par D gate Y0 R0 j).2).out
    refine low1_out _ (low1_gpassZ P hP (hX j) ?_ ih)
    rw [runStW_clock]; omega

/-- **`PendFloor` from `Low1`** (with `D ≥ 1` and `(J0).pend`). -/
theorem pendFloor_of_low1 (P : Params) (hP : P.Valid) (hC : 0 ≤ P.Cinvt) {Y : GState L} (h : Low1 Y) : QPBXTCCoinc.PendFloor P Y := by
  intro q _
  by_cases h2 : 2 ≤ (Y.st.pend.entry q).grade
  · exact Or.inl h2
  · right
    have h1 := h q (by omega)
    have hD := J10Pass.one_le_Dprev P hP hC Y.st.k
    exact h1.trans (one_le_pow₀ hD)

/-! ## 3. At `F3` -/

section F3
variable {Pd : DisorderLaw} {q : QXFinal3.Par}

/-- **`PendFloorStmt` at `F3`**, every `γ` in range: no residual. -/
theorem pendFloorStmt_F3 {γ : ℝ} (hγ : (QXFinal3.F3 Pd q).InRange γ) :
    QPBXTCCoinc.PendFloorStmt (Pd := Pd) (q := q) γ := by
  intro L ω hω j
  have h := QXFinal.legal_X Pd.densityBound hγ
  have hP : ((QXFinal3.F3 Pd q).Pr γ ω).Valid := SH.withRq_valid _ h.valid
  have hC : 0 ≤ ((QXFinal3.F3 Pd q).Pr γ ω).Cinvt := h.compat.cinvt_nonneg
  have hX : ∀ j, WellFormed ((QXFinal3.F3 Pd q).Pr γ ω) ω 0
      ((QXFinal3.F3 Pd q).runAt γ ω L j).1.st := fun j => (QPFacts.run_inv h hω L j).1.wf
  refine pendFloor_of_low1 _ hP hC ?_
  exact low1_runStW _ hP _ _ _ _ _ hX (le_refl 1) (low1_startY _ _ _ _ _ _ _) j

/-- **TREE-LINK at `F3`, `cutYO`, `θ = 2/3`**, from the constant inequality alone. -/
theorem treeLink_F3O_cres (hc : QPBXTCCoinc.CresConst) {γ : ℝ}
    (hγ : (QXFinal3.F3 Pd q).InRange γ) : TreeLinkStmtCO (QXFinal3.F3 Pd q) γ (2 / 3) :=
  QPBXTCCoinc.treeLink_F3O_floor hc hγ (pendFloorStmt_F3 hγ)

/-- **`SpineStmt` at `F3`** from the constant inequality alone. -/
theorem spine_F3_cres (hc : QPBXTCCoinc.CresConst) {γ : ℝ}
    (hγ : (QXFinal3.F3 Pd q).InRange γ) : SpineStmt (QXFinal3.F3 Pd q) γ :=
  QPBXTCCoinc.spine_F3 hγ (QPBXTCCoinc.qOrigStmt_F3 hc hγ (pendFloorStmt_F3 hγ))

/-- **`CoincStmt` at `F3`** (every `θ`) from the constant inequality alone. -/
theorem coinc_F3_cres (hc : QPBXTCCoinc.CresConst) {γ : ℝ}
    (hγ : (QXFinal3.F3 Pd q).InRange γ) (θ : ℝ) : CoincStmt (QXFinal3.F3 Pd q) γ θ :=
  QPBXTCCoinc.coinc_F3 hγ (QPBXTCCoinc.qOrigStmt_F3 hc hγ (pendFloorStmt_F3 hγ)) θ

end F3

end QPBXTCFloor

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPBXTCFloor
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {Pd : DisorderLaw} {q : QXFinal3.Par}

set_option linter.unusedSectionVars false in
theorem pendFloorStmt_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec Pd q).InRange γ) :
    QPBXTCCoinc.PendFloorStmtg Crec (Pd := Pd) (q := q) γ := by
  intro L ω hω j
  have h := QXFinal.legal_X Pd.densityBound hγ
  have hP : ((QXFinal3.F3g Crec Pd q).Pr γ ω).Valid := SH.withRq_valid _ h.valid
  have hC : 0 ≤ ((QXFinal3.F3g Crec Pd q).Pr γ ω).Cinvt := h.compat.cinvt_nonneg
  have hX : ∀ j, WellFormed ((QXFinal3.F3g Crec Pd q).Pr γ ω) ω 0
      ((QXFinal3.F3g Crec Pd q).runAt γ ω L j).1.st := fun j => (QPFacts.run_inv h hω L j).1.wf
  refine pendFloor_of_low1 _ hP hC ?_
  exact low1_runStW _ hP _ _ _ _ _ hX (le_refl 1) (low1_startY _ _ _ _ _ _ _) j

theorem treeLink_F3O_cresg (hc : QPBXTCCoinc.CresConst) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec Pd q).InRange γ) : TreeLinkStmtCO (QXFinal3.F3g Crec Pd q) γ (2 / 3) :=
  QPBXTCCoinc.treeLink_F3O_floorg hc hγ (pendFloorStmt_F3g hγ)

theorem spine_F3_cresg (hc : QPBXTCCoinc.CresConst) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec Pd q).InRange γ) : SpineStmt (QXFinal3.F3g Crec Pd q) γ :=
  QPBXTCCoinc.spine_F3g hγ (QPBXTCCoinc.qOrigStmt_F3g hc hγ (pendFloorStmt_F3g hγ))

theorem coinc_F3_cresg (hc : QPBXTCCoinc.CresConst) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec Pd q).InRange γ) (θ : ℝ) : CoincStmt (QXFinal3.F3g Crec Pd q) γ θ :=
  QPBXTCCoinc.coinc_F3g hγ (QPBXTCCoinc.qOrigStmt_F3g hc hγ (pendFloorStmt_F3g hγ)) θ

end QPBXTCFloor
