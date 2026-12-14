import imbrie.QULcIso
import imbrie.QPLRPrin
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Code

/-! # QULcH0 · `h0` between the two formal starts: Type I, Type II, and `L = 0`

Round of 2026-12-07 19:00, worker QULc. Log: `QU_LC_log.md`.

From `QULcIso.h0_locEq` (names and values of the start inside `K`, two masks, two samples, no margin):

* `h0_sample` (one mask, two samples);
* `fstartY_Pr`: the start does not read the radius field of `F.Pr γ ω` (so the two starts of a witness,
  at `F.Pr γ ω` and `F.Pr γ ω'`, are starts at ONE parameter record);
* **Type I** (`h0_T1`, `iv0_T1`: the clause `k = 0` of `QPLR.T1Runs.iv`), at every row witness with
  `L ≥ 1` and every box whose sites lie in `resBox e`;
* **Type II** (`h0_T2`, `iv0_T2`: the clause `k = 0` of `QPLR.T2Runs.two.iv` at upstream's sample
  `ext (QuC e) ω`), at every class with `LocData` and `L ≥ 1` and every box whose sites lie in `Qu e`;
* **`L = 0`** (`not_locEq_L0`, `bond_wL_out`): at `L = 0` the bare boundary atom `J_{o−1}` has empty
  support, so it lies in every box; the starts are NOT `LocEq` when `J_{o−1}` differs. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULcH0

open MBL ImbrieModel PX QPRun QPT1Def QPT1Price QPRLT1 QULcIso
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## 1. The two halves -/

/-- **The sample change at one mask**: blocks of `K` (and `J_{o−1}` when `0 ∈ K`) agree. -/
theorem h0_sample (P : Params) (n : Numerics) (μ : ℤ → Bool) {ω ω' : Disorder} {o : ℤ}
    (plus : Config L) {K : Finset (Fin L)} (hs : SampAgree K o ω ω') :
    QLRun.LocEq K (FC.fstartY P n μ ω o L plus) (FC.fstartY P n μ ω' o L plus) :=
  h0_locEq P n plus (Q := ⟨0, max 0 ((L : ℤ) - 1), le_max_left _ _⟩)
    (fun i _ => ⟨Int.natCast_nonneg _, le_max_of_le_right (by have := i.isLt; omega)⟩)
    (fun _ _ _ => rfl) hs

private theorem fstartY_withRq (P : Params)
    (r : (L : ℕ) → (Pt : PX.Partition L) → Finset (Fin Pt.n) → ℕ → ℝ) (n : Numerics)
    (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (plus : Config L) :
    FC.fstartY { P with rq := r } n μ ω o L plus = FC.fstartY P n μ ω o L plus := by
  have hst : FC.startStYm { P with rq := r } n μ ω o L plus = FC.startStYm P n μ ω o L plus := by
    refine I1OpStep.state_ext rfl rfl HEq.rfl HEq.rfl rfl rfl rfl HEq.rfl ?_ ?_ ?_ rfl rfl
    · exact heq_of_eq (funext fun j => by cases j <;> rfl)
    · exact HEq.rfl
    · exact HEq.rfl
  exact I1OpStep.gstate_ext hst rfl HEq.rfl

/-- **The start does not read the radius field `rq`**: the starts at `F.Pr γ ω₁` and `F.Pr γ ω₂` are
the same state. -/
theorem fstartY_Pr (F : RuleFam) (γ : ℝ) (ω₁ ω₂ : Disorder) (n : Numerics) (μ : ℤ → Bool)
    (ω : Disorder) (o : ℤ) (plus : Config L) :
    FC.fstartY (F.Pr γ ω₁) n μ ω o L plus = FC.fstartY (F.Pr γ ω₂) n μ ω o L plus :=
  (fstartY_withRq (F.P γ) _ n μ ω o plus).trans (fstartY_withRq (F.P γ) _ n μ ω o plus).symm

/-! ## 2. Type I -/

theorem maskAgree_T1 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    (hle : CD.lo e + 1 ≤ CD.hi e) : LR.MaskAgree L ⟨CD.lo e + 1, CD.hi e, hle⟩ 0 μ (maskL e r) := by
  intro i h1 h2
  have hm : maskQ e μ = r.2.1 := hW.2.2.2.2.2.2
  have hres : (0 + ((i : ℕ) : ℤ)) ∈ resBox e := by
    simp only [resBox, Finset.mem_Icc]
    simp only at h1 h2
    omega
  show μ (0 + ((i : ℕ) : ℤ)) =
    decide ((0 + ((i : ℕ) : ℤ)) ∈ r.2.1 ∨ (0 + ((i : ℕ) : ℤ)) ∉ resBox e)
  rw [← hm]
  simp only [maskQ, Finset.mem_filter, hres, true_and, not_true_eq_false, or_false]
  cases μ (0 + ((i : ℕ) : ℤ)) <;> rfl

theorem sampAgree_T1 {e : CD.Key} (ω : Disorder) {K : Finset (Fin L)}
    (hK : ∀ x ∈ K, ((x : ℕ) : ℤ) ∈ resBox e) (hL : 0 < L) : SampAgree K 0 ω (QPLR.wL e ω) := by
  have hb := blockEq_ofBox e ω
  refine ⟨fun i hi => ?_, fun h0 => ?_⟩
  · have := hb _ (resBox_subset_box e (hK i hi))
    simpa only [zero_add] using this
  · have hr := hK _ (h0 ⟨0, hL⟩ rfl)
    simp only [resBox, Finset.mem_Icc, Nat.cast_zero] at hr
    have hm : (-1 : ℤ) ∈ CD.box e := by
      simp only [CD.box, Finset.mem_Icc]
      omega
    have := (hb _ hm).2.2
    simpa only [zero_sub] using this

/-- **`h0` for Type I** at every row witness (`L ≥ 1`) and every box inside `resBox e`. -/
theorem h0_T1 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    (hL : 0 < L) {K : Finset (Fin L)} (hK : ∀ x ∈ K, ((x : ℕ) : ℤ) ∈ resBox e) :
    QLRun.LocEq K (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) := by
  rw [fstartY_Pr F γ (QPLR.wL e ω) ω]
  by_cases hle : CD.lo e + 1 ≤ CD.hi e
  · refine h0_locEq (F.Pr γ ω) (F.n γ) (F.plus L) (Q := ⟨CD.lo e + 1, CD.hi e, hle⟩) ?_
      (maskAgree_T1 hW hle) (sampAgree_T1 ω hK hL)
    intro i hi
    have := hK i hi
    simp only [resBox, Finset.mem_Icc] at this
    exact this
  · have hK0 : K = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have := hK x hx
      simp only [resBox, Finset.mem_Icc] at this
      omega
    subst hK0
    exact h0_locEq (F.Pr γ ω) (F.n γ) (F.plus L) (Q := ⟨-1, -1, le_rfl⟩)
      (fun i hi => absurd hi (Finset.notMem_empty _)) (fun i _ h2 => absurd h2 (by simp; omega))
      (sampAgree_T1 ω hK hL)

/-- **The clause `k = 0` of `QPLR.T1Runs.iv`**, in its exact form. -/
theorem iv0_T1 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    (hL : 0 < L) {K : Finset (Fin L)} (hK : ∀ x ∈ K, ((x : ℕ) : ℤ) ∈ resBox e) :
    QLRun.LocEq K (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H 0)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) 0) :=
  h0_T1 hW hL hK

/-! ## 3. Type II -/

open QPT2Cat QPT2Code in
theorem mem_sitesOf_iff (τ0 : ℝ) (ω : Disorder) (e : CD.Key) {x : ℤ} (h1 : CD.lo e + 1 ≤ x)
    (h2 : x ≤ CD.hi e) :
    x ∈ sitesOf (CD.lo e + 1) (maskBits τ0 ω (CD.lo e + 1) (mQ e)) ↔ τ0 ≤ |transverse ω x| := by
  refine ⟨fun h => (mem_sitesOf_maskBits h).2.2, fun h => ?_⟩
  have hlen : (maskBits τ0 ω (CD.lo e + 1) (mQ e)).length = mQ e := by
    unfold maskBits
    rw [List.length_map, List.length_range]
  have hk : (x - (CD.lo e + 1)).toNat < mQ e := by
    unfold mQ
    omega
  have hg : (maskBits τ0 ω (CD.lo e + 1) (mQ e)).getD (x - (CD.lo e + 1)).toNat false =
      Birth.Stage.hardMask τ0 ω (CD.lo e + 1 + ((x - (CD.lo e + 1)).toNat : ℤ)) := by
    unfold maskBits
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    rfl
  have hx : CD.lo e + 1 + ((x - (CD.lo e + 1)).toNat : ℤ) = x := by omega
  simp only [sitesOf, Finset.mem_image, Finset.mem_filter, Finset.mem_range, hlen]
  refine ⟨(x - (CD.lo e + 1)).toNat, ⟨hk, ?_⟩, hx⟩
  rw [hg, hx]
  simpa [Birth.Stage.hardMask] using h

open QPT2Cat in
theorem maskAgree_T2 {F : RuleFam} {γ : ℝ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : QPRLT2.LocData F γ L ω j e c) (hle : CD.lo e + 1 ≤ CD.hi e) :
    LR.MaskAgree L ⟨CD.lo e + 1, CD.hi e, hle⟩ 0 (PX.SB.mask (F.n γ) ω) (maskFn (Qu e) c) := by
  intro i h1 h2
  simp only at h1 h2
  have hx : (0 + ((i : ℕ) : ℤ)) ∈ Qu e := by
    simp only [Qu, Finset.mem_Icc]
    omega
  show Birth.Stage.hardMask (F.n γ).τ0 ω (0 + ((i : ℕ) : ℤ)) =
    decide ((0 + ((i : ℕ) : ℤ)) ∈ c.mask ∨ (0 + ((i : ℕ) : ℤ)) ∉ Qu e)
  rw [hc.2]
  simp only [hx, not_true_eq_false, or_false]
  unfold Birth.Stage.hardMask
  exact decide_eq_decide.mpr (mem_sitesOf_iff _ ω e (by omega) (by omega)).symm

open QPT2Cat in
theorem sampAgree_T2 {e : CD.Key} (ω : Disorder) {K : Finset (Fin L)}
    (hK : ∀ x ∈ K, ((x : ℕ) : ℤ) ∈ Qu e) (hL : 0 < L) : SampAgree K 0 ω (ext (QuC e) ω) := by
  have hb := blockEq_ext (QuC e) ω
  refine ⟨fun i hi => ?_, fun h0 => ?_⟩
  · have := hb _ (Qu_subset_QuC e (hK i hi))
    simpa only [zero_add] using this
  · have hr := hK _ (h0 ⟨0, hL⟩ rfl)
    simp only [Qu, Finset.mem_Icc, Nat.cast_zero] at hr
    have hm : (-1 : ℤ) ∈ QuC e := by
      rw [mem_QuC_iff]
      by_cases hl : CD.lo e = -1
      · exact Or.inr ⟨hl, rfl, by omega⟩
      · left
        simp only [Qu, Finset.mem_Icc]
        omega
    have := (hb _ hm).2.2
    simpa only [zero_sub] using this

open QPT2Cat in
/-- **`h0` for Type II** at upstream's sample `ext (QuC e) ω`, at every class with `LocData` (`L ≥ 1`)
and every box inside `Qu e`. -/
theorem h0_T2 {T : T2Par} {F : RuleFam} {γ : ℝ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : QPRLT2.LocData F γ L ω j e c) (hL : 0 < L) {K : Finset (Fin L)}
    (hK : ∀ x ∈ K, ((x : ℕ) : ℤ) ∈ Qu e) :
    QLRun.LocEq K (FC.fstartY (wpar T F γ ω).P (F.n γ) (PX.SB.mask (F.n γ) ω) ω 0 L (F.plus L))
      (FC.fstartY (wpar T F γ (ext (QuC e) ω)).P (F.n γ) (maskFn (Qu e) c) (ext (QuC e) ω) 0 L
        (F.plus L)) := by
  show QLRun.LocEq K (FC.fstartY (F.Pr γ ω) (F.n γ) (PX.SB.mask (F.n γ) ω) ω 0 L (F.plus L))
    (FC.fstartY (F.Pr γ (ext (QuC e) ω)) (F.n γ) (maskFn (Qu e) c) (ext (QuC e) ω) 0 L (F.plus L))
  rw [fstartY_Pr F γ (ext (QuC e) ω) ω]
  by_cases hle : CD.lo e + 1 ≤ CD.hi e
  · refine h0_locEq (F.Pr γ ω) (F.n γ) (F.plus L) (Q := ⟨CD.lo e + 1, CD.hi e, hle⟩) ?_
      (maskAgree_T2 hc hle) (sampAgree_T2 ω hK hL)
    intro i hi
    have := hK i hi
    simp only [Qu, Finset.mem_Icc] at this
    exact this
  · have hK0 : K = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have := hK x hx
      simp only [Qu, Finset.mem_Icc] at this
      omega
    subst hK0
    exact h0_locEq (F.Pr γ ω) (F.n γ) (F.plus L) (Q := ⟨-1, -1, le_rfl⟩)
      (fun i hi => absurd hi (Finset.notMem_empty _)) (fun i _ h2 => absurd h2 (by simp; omega))
      (sampAgree_T2 ω hK hL)

open QPT2Cat in
/-- **The clause `k = 0` of `QPLR.T2Runs.two … .iv`**, in its exact form (`QPLR.fZ` at clock `0`). -/
theorem iv0_T2 {T : T2Par} {F : RuleFam} {γ : ℝ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : QPRLT2.LocData F γ L ω j e c) (hL : 0 < L) {K : Finset (Fin L)}
    (hK : ∀ x ∈ K, ((x : ℕ) : ℤ) ∈ Qu e) :
    QLRun.LocEq K
      (QPLR.fZ (wpar T F γ ω) (F.D L)
        (FC.fstartY (wpar T F γ ω).P (F.n γ) (PX.SB.mask (F.n γ) ω) ω 0 L (F.plus L)) I1Geom.reg0
        (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) 0)
      (QPLR.fZ (wpar T F γ (ext (QuC e) ω)) (F.D L)
        (FC.fstartY (wpar T F γ (ext (QuC e) ω)).P (F.n γ) (maskFn (Qu e) c) (ext (QuC e) ω) 0 L
          (F.plus L)) I1Geom.reg0 c.hist 0) :=
  h0_T2 hc hL hK

/-! ## 4. `L = 0` -/

theorem yRun_L0 (N : ℕ) (μ : ℤ → Bool) (o : ℤ) (k : ℕ) :
    (I1YRoster.yRun N μ o 0 k).diagonal = [] ∧ (I1YRoster.yRun N μ o 0 k).regular = [] := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hd, hr⟩ := ih
    have hl : ∀ (gs : List (I1ZRoster.RT 0)) (p : ℕ), I1ZRoster.rLayer gs [] p = [] := by
      intro gs p
      induction p with
      | zero => rfl
      | succ p ihp =>
        show (gs.flatMap fun g => I1ZRoster.rChildren g (I1ZRoster.rLayer gs [] p)) = []
        rw [ihp]
        simp [I1ZRoster.rChildren]
    refine ⟨?_, ?_⟩
    · show (I1YRoster.yRun N μ o 0 k).diagonal ++
        ((I1YRoster.yRun N μ o 0 k).regular.filter (I1ZRoster.rSelect (k + 1))).map I1YRoster.yDiag = []
      rw [hd, hr]
      rfl
    · show (I1YRoster.yRun N μ o 0 k).regular.filter (fun x => !I1ZRoster.rSelect (k + 1) x) ++
        I1ZRoster.rFiniteWords N (I1ZRoster.rCorrection (I1YRoster.yGens (k + 1) (I1YRoster.yRun N μ o 0 k))
          (((I1YRoster.yRun N μ o 0 k).regular.filter (I1ZRoster.rSelect (k + 1))).map I1YRoster.yOff)
          (((I1YRoster.yRun N μ o 0 k).diagonal ++
            ((I1YRoster.yRun N μ o 0 k).regular.filter (I1ZRoster.rSelect (k + 1))).map
              I1YRoster.yDiag) ++
            (I1YRoster.yRun N μ o 0 k).regular.filter (fun x => !I1ZRoster.rSelect (k + 1) x))) = []
      simp only [hd, hr, List.filter_nil, List.map_nil, List.append_nil, List.nil_append]
      unfold I1ZRoster.rFiniteWords I1ZRoster.rCorrection I1YRoster.yGens
      simp [hr, hl]

/-- **At `L = 0` the starts are not `LocEq` on any box when `J_{o−1}` differs**: the bare boundary
atom `J_{o−1}` has empty support, hence lies in every box, and its operator reads `J_{o−1}`. -/
theorem not_locEq_L0 (P P' : Params) (n n' : Numerics) (μ μ' : ℤ → Bool) {ω ω' : Disorder} (o : ℤ)
    (plus plus' : Config 0) (K : Finset (Fin 0)) (h : bond ω (o - 1) ≠ bond ω' (o - 1)) :
    ¬ QLRun.LocEq K (FC.fstartY P n μ ω o 0 plus) (FC.fstartY P' n' μ' ω' o 0 plus') := by
  rintro ⟨e, hv⟩
  have hx : I1RLDefs.aSupp (FC.fstartY P n μ ω o 0 plus) (.inl (.inr 0)) ⊆ K :=
    fun a _ => a.elim0
  have ha := hv.atom ⟨.inl (.inr 0), hx⟩
  have key : ∀ j : (FC.fstartY P' n' μ' ω' o 0 plus').st.aIdx,
      ((FC.fstartY P' n' μ' ω' o 0 plus').st.atom j).op =
        ((FC.fstartY P n μ ω o 0 plus).st.atom (.inl (.inr 0))).op → False := by
    intro j hj
    rcases j with (i | k) | p
    · exact i.elim0
    · have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
      subst hk
      have h1 : bareTerm ω' o (.inr (0 : Fin (0 + 1))) = bareTerm ω o (.inr 0) := hj
      have h2 := congrFun (congrFun h1 (fun i => i.elim0)) (fun i => i.elim0)
      have hl : leftSpin (L := 0) (fun i => i.elim0) 0 = 1 := rfl
      have hr : rightSpin (L := 0) (fun i => i.elim0) 0 = 1 := rfl
      simp only [bareTerm, Matrix.diagonal_apply_eq, hl, hr, mul_one, Fin.val_zero, Nat.cast_zero,
        add_zero] at h2
      exact h (by exact_mod_cast h2.symm)
    · have hd := (yRun_L0 (PX.SB.K P') μ' o (PX.SB.K P')).1
      have hlen : (FC.sOutYm P' μ' o 0).diagonal.length = 0 := by
        show (I1YRoster.yRun (PX.SB.K P') μ' o 0 (PX.SB.K P')).diagonal.length = 0
        rw [hd]
        rfl
      exact (Fin.cast hlen p.1.1).elim0
  exact key _ ha

/-- Outside `box e` the local sample's bond is `0`. -/
theorem bond_wL_out {e : CD.Key} (ω : Disorder) {x : ℤ} (hx : x ∉ CD.box e) :
    bond (QPLR.wL e ω) x = 0 := by
  simp [QPLR.wL, ofBox, QPT2Cat.ofSample, bond, hx]

end QULcH0
