import imbrie.DTS3Eig
import imbrie.DTDefs

/-!
# DTS3 · item S3, `tabLoc_step` and `gapInv_step` (DT round)

Helper file; the root statements are `PX.DT.tabLoc_step`, `PX.DT.gapInv_step` in `DTStep.lean`. Imports
`DTS3Eig` and `DTDefs` (not `DTStep`), so the lemmas take the fields of `StepW` they use as
separate hypotheses (`ClockH`, `loc`, `sep`, `cellS`).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace PX.DT

open MBL ImbrieModel PX.PW PX.RS

variable {L : ℕ}

section Tables
variable {W : I1WRun.WPar} (D : Diag L) {ω : Disorder} {o : ℤ} {c : PP.StepCfg} {Z : GState L}
  {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ} {bs : List (PP.Iv × PP.Iv × PP.Iv)}

/-- The cores after the commits that meet `Λ`: survivors (guard off every new `B`) or new cores. -/
theorem regIn_after (hR : I1TStep.ClockH F bs) {Pc : PP.Core}
    (hPc : Pc ∈ I1TCover.regIn (L := L) (I1OpStep.cc (I1OpStep.commitBs c F bs))) :
    (Pc ∈ I1TCover.regIn (L := L) F ∧
      ∀ τ : I1OpStep.TIx L bs, Disjoint (clip L Pc.guard) (clip L (I1OpStep.tB τ))) ∨
      ∃ τ : I1OpStep.TIx L bs, Pc = I1TStepAux.newCore c (bs.get τ.1) := by
  obtain ⟨hm, hne⟩ := I1TCover.mem_regIn.mp hPc
  have hm' : Pc ∈ (I1OpStep.commitBs c F bs).cores := hm
  rw [I1TStepAux.commitBs_cores c bs F (I1TStep.bs_notSub hR), List.mem_append] at hm'
  rcases hm' with h | h
  · left
    rw [List.mem_filter] at h
    have hPc' : Pc ∈ I1TCover.regIn (L := L) F := I1TCover.mem_regIn.mpr ⟨h.1, hne⟩
    refine ⟨hPc', (I1TStep.keep_iff hR hPc').mpr fun q hq => ?_⟩
    have := (List.all_eq_true.mp h.2) q hq
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this
  · right
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
    exact ⟨⟨i, hne⟩, rfl⟩

/-- A survivor keeps its working table. -/
theorem wtab_keep (hR : I1TStep.ClockH F bs) {Pc : PP.Core} (hPc : Pc ∈ I1TCover.regIn (L := L) F)
    (hk : ∀ τ : I1OpStep.TIx L bs, Disjoint (clip L Pc.guard) (clip L (I1OpStep.tB τ))) :
    wtab (I1TStep.gS W D c Z F bs).out.st (clip L Pc.iv) = wtab Z.st (clip L Pc.iv) := by
  obtain ⟨hPcF, hne⟩ := I1TCover.mem_regIn.mp hPc
  have hKB : ∀ τ : I1OpStep.TIx L bs, Disjoint (clip L Pc.iv) (clip L (I1OpStep.tB τ)) := fun τ =>
    Finset.disjoint_of_subset_left (clip_mono (hR.K3 Pc hPcF)) (hk τ)
  have hun : ∀ j, I1TCover.IsTabOf Z.st j (clip L Pc.iv) →
      (I1TStep.gS W D c Z F bs).asgA j = none := by
    rintro j ⟨ρ, hρ⟩
    rw [I1TStep.asgA_none_iff]
    intro τ ha
    rw [I1TStep.asgAtom_table hρ] at ha
    obtain ⟨i, hi⟩ := ha
    rw [Finset.mem_inter] at hi
    exact Finset.disjoint_left.mp (hKB τ) hi.1 hi.2
  unfold wtab
  symm
  refine Finset.sum_bij (fun j hj => (Sum.inl ⟨j, hun j (Finset.mem_filter.mp hj).2⟩ :
      (I1TStep.gS W D c Z F bs).out.st.aIdx)) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ h
    have := Sum.inl.inj h
    exact congrArg Subtype.val this
  · intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    rcases x with ⟨j, h⟩ | τ
    · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, rfl⟩
    · exfalso
      obtain ⟨ρ, hρ⟩ := hx'
      have hK : AtomKind.table (clip L (I1OpStep.tB τ)) ((I1TStep.gS W D c Z F bs).rho τ) =
          AtomKind.table (clip L Pc.iv) ρ := hρ
      have e := (AtomKind.table.inj hK).1
      obtain ⟨i, hi⟩ := hne
      exact Finset.disjoint_left.mp (hKB τ) hi (e ▸ hi)
  · intro j _
    rfl

/-- The working table of a new core is the new table `F_τ`. -/
theorem wtab_new (hR : I1TStep.ClockH F bs) (τ : I1OpStep.TIx L bs) :
    wtab (I1TStep.gS W D c Z F bs).out.st (clip L (I1OpStep.tB τ)) =
      (I1TStep.gS W D c Z F bs).Ftab τ := by
  unfold wtab
  exact (Finset.sum_eq_single_of_mem (Sum.inr τ : (I1TStep.gS W D c Z F bs).out.st.aIdx)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, rfl⟩⟩)
    (fun x hx hne => absurd (I1TStep.tab_new D hR τ x (Finset.mem_filter.mp hx).2) hne)).trans rfl

/-- `F_τ = T_B K_B T_B^*` (the other cell rotations miss the cell of `τ`). -/
theorem Ftab_eq (hl : I1VFrame.BirthLoc W.P Z (I1OpStep.cc (I1OpStep.commitBs c F bs)) bs)
    (hs : I1VFrame.BirthSep W.P Z (I1OpStep.cc (I1OpStep.commitBs c F bs)) bs)
    (τ : I1OpStep.TIx L bs) :
    (I1TStep.gS W D c Z F bs).Ftab τ =
      (I1OpStep.sRot W.P D Z (I1OpStep.tC τ) (I1OpStep.tB τ)).val *
        birthOp W.P Z (I1OpStep.tC τ) (I1OpStep.tB τ) *
        star (I1OpStep.sRot W.P D Z (I1OpStep.tC τ) (I1OpStep.tB τ)).val := by
  set R' := I1OpStep.cc (I1OpStep.commitBs c F bs)
  have hK := I1VFrame.Atab_eq W.P D Z R' bs hs τ
  have hX : MFI.SupportedOn ((I1OpStep.sPart L R').cell (I1OpStep.sCell R' bs τ))
      ((I1OpStep.stepData W.P D Z R' bs).Atab τ) := by
    rw [hK]
    exact (hl τ).2
  have key := rsG_conj_gates ((I1OpStep.sPart L R').cell (I1OpStep.sCell R' bs τ))
    ((I1OpStep.sPart L R').cell_nonempty _)
    ((I1OpStep.stepData W.P D Z R' bs).T (I1OpStep.sCell R' bs τ))
    ((I1OpStep.stepData W.P D Z R' bs).Atab τ) hX
    (I1VFrame.T_supp W.P D Z R' bs hl _)
    ((I1OpStep.sPart L R').parts (I1OpStep.stepData W.P D Z R' bs).T)
    (Partition.parts_supported _ _ (I1VFrame.T_supp W.P D Z R' bs hl))
    (Partition.parts_pairwise _ _) (by
      intro x hx
      obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
      by_cases hc : c' = I1OpStep.sCell R' bs τ
      · subst hc
        exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ((I1OpStep.sPart L R').cell_disjoint hc))
  have e1 : (I1OpStep.stepData W.P D Z R' bs).Ftab τ =
      (BHComponents.gates ((I1OpStep.sPart L R').parts (I1OpStep.stepData W.P D Z R' bs).T) : Op L) *
        (I1OpStep.stepData W.P D Z R' bs).Atab τ *
        star (BHComponents.gates
          ((I1OpStep.sPart L R').parts (I1OpStep.stepData W.P D Z R' bs).T) : Op L) := rfl
  show (I1OpStep.stepData W.P D Z R' bs).Ftab τ = _
  rw [e1, key, ite_eq_left ⟨_, List.mem_ofFn.2 ⟨I1OpStep.sCell R' bs τ, rfl⟩, rfl⟩,
    I1VFrame.T_of_cell W.P D Z R' bs hs τ, hK]

/-- The birth matrix acts on the new guard, and `B ⊆ S` (from (BL) and `cellS`). -/
theorem birth_supp (hl : I1VFrame.BirthLoc W.P Z (I1OpStep.cc (I1OpStep.commitBs c F bs)) bs)
    (hcS : ∀ τ : I1OpStep.TIx L bs,
      (I1OpStep.sPart L (I1OpStep.cc (I1OpStep.commitBs c F bs))).cell
        (I1OpStep.sCell (I1OpStep.cc (I1OpStep.commitBs c F bs)) bs τ) =
      clip L (I1VCompose.tS τ)) (τ : I1OpStep.TIx L bs) :
    clip L (I1OpStep.tB τ) ⊆ clip L (I1VCompose.tS τ) ∧
      MFI.SupportedOn (clip L (I1VCompose.tS τ)) (birthOp W.P Z (I1OpStep.tC τ) (I1OpStep.tB τ)) := by
  have h := hl τ
  rw [hcS τ] at h
  exact h

theorem tabLoc_step_aux (hR : I1TStep.ClockH F bs)
    (hl : I1VFrame.BirthLoc W.P Z (I1OpStep.cc (I1OpStep.commitBs c F bs)) bs)
    (hs : I1VFrame.BirthSep W.P Z (I1OpStep.cc (I1OpStep.commitBs c F bs)) bs)
    (hcS : ∀ τ : I1OpStep.TIx L bs,
      (I1OpStep.sPart L (I1OpStep.cc (I1OpStep.commitBs c F bs))).cell
        (I1OpStep.sCell (I1OpStep.cc (I1OpStep.commitBs c F bs)) bs τ) =
      clip L (I1VCompose.tS τ))
    (hTL : TabLoc Z.st F) :
    TabLoc (I1TStep.gS W D c Z F bs).out.st (I1OpStep.cc (I1OpStep.commitBs c F bs)) := by
  intro Pc hPc
  rcases regIn_after hR hPc with ⟨hPc', hk⟩ | ⟨τ, rfl⟩
  · rw [I1FTens.Loc, wtab_keep D hR hPc' hk]
    exact hTL Pc hPc'
  · show I1FTens.Loc (clip L (I1VCompose.tS τ)) (wtab _ (clip L (I1OpStep.tB τ)))
    rw [wtab_new D hR τ, Ftab_eq D hl hs τ]
    obtain ⟨hBS, hA⟩ := birth_supp hl hcS τ
    have hU := I1VFrame.sRot_supp W.P D Z hBS hA
    exact IntervalAverage.SupportedOn.mul' (IntervalAverage.SupportedOn.mul' hU hA)
      (IntervalAverage.SupportedOn.star' hU)

/-! ### The gap read off the gate -/

theorem abs_div_le_one_of {x g : ℝ} (h : g = 0 ∨ |x| ≤ |g|) : |x / g| ≤ 1 := by
  by_cases hg : g = 0
  · rw [hg, div_zero, abs_zero]; exact zero_le_one
  · rcases h with h | h
    · exact absurd h hg
    · rw [abs_div, div_le_one (abs_pos.mpr hg)]; exact h

/-- `I1Gate.one_le_gateSum` with `|f_p| ≥ 1/2` read from `|x/g| ≤ 1` (any sign of `g`, also `g = 0`). -/
theorem one_le_gateSum_of {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d] (p : ℕ) (g : ℝ)
    (lam : ι → d → ℝ) (y : ι) {a a' : d} (haa : a ≠ a')
    (h : g = 0 ∨ |lam y a - lam y a'| ≤ |g|) : 1 ≤ I1Gate.gateSum p g lam := by
  have hF : ∀ y a a', 0 ≤ I1Gate.fp p ((lam y a - lam y a') / g) := fun _ _ _ => I1Gate.fp_nonneg _ _
  have hin : ∀ y a, 0 ≤ ∑ b ∈ Finset.univ.erase a, I1Gate.fp p ((lam y a - lam y b) / g) :=
    fun y a => Finset.sum_nonneg fun b _ => hF y a b
  have h1 : (1 : ℝ) / 2 ≤ I1Gate.fp p ((lam y a - lam y a') / g) :=
    I1Gate.half_le_fp _ (abs_div_le_one_of h)
  have h2 : (1 : ℝ) / 2 ≤ I1Gate.fp p ((lam y a' - lam y a) / g) := by
    apply I1Gate.half_le_fp _ (abs_div_le_one_of _)
    rw [abs_sub_comm]; exact h
  have h3 : I1Gate.fp p ((lam y a - lam y a') / g) ≤
      ∑ b ∈ Finset.univ.erase a, I1Gate.fp p ((lam y a - lam y b) / g) :=
    Finset.single_le_sum (f := fun b => I1Gate.fp p ((lam y a - lam y b) / g)) (fun b _ => hF y a b)
      (Finset.mem_erase.2 ⟨haa.symm, Finset.mem_univ _⟩)
  have h4 : I1Gate.fp p ((lam y a' - lam y a) / g) ≤
      ∑ b ∈ Finset.univ.erase a', I1Gate.fp p ((lam y a' - lam y b) / g) :=
    Finset.single_le_sum (f := fun b => I1Gate.fp p ((lam y a' - lam y b) / g)) (fun b _ => hF y a' b)
      (Finset.mem_erase.2 ⟨haa, Finset.mem_univ _⟩)
  have h5 : (∑ b ∈ Finset.univ.erase a, I1Gate.fp p ((lam y a - lam y b) / g)) +
      ∑ b ∈ Finset.univ.erase a', I1Gate.fp p ((lam y a' - lam y b) / g) ≤
      ∑ c, ∑ b ∈ Finset.univ.erase c, I1Gate.fp p ((lam y c - lam y b) / g) := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun c => ∑ b ∈ Finset.univ.erase c, I1Gate.fp p ((lam y c - lam y b) / g))
      (Finset.subset_univ {a, a'}) (fun c _ _ => hin y c)
    rwa [Finset.sum_pair haa] at h
  have h6 : ∑ c, ∑ b ∈ Finset.univ.erase c, I1Gate.fp p ((lam y c - lam y b) / g) ≤
      I1Gate.gateSum p g lam :=
    Finset.single_le_sum
      (f := fun y => ∑ c, ∑ b ∈ Finset.univ.erase c, I1Gate.fp p ((lam y c - lam y b) / g))
      (fun y _ => Finset.sum_nonneg fun c _ => hin y c) (Finset.mem_univ y)
  linarith

/-- **The gap from the gate**: if `ϑ(𝖲_B) ≠ 0` for an operator `K` on `S` flipping inside `B ⊆ S`,
then `g ≠ 0` and the diagonal entries of `T_B K T_B^*` (`T_B` the controlled diagonalisation of the
slices by `D`) at two configurations that differ only on `B` are more than `|g|` apart. -/
theorem gap_of_gate (par : I1FRun.Params) (D : Diag L) {K : Op L} {B S : Finset (Fin L)}
    (hBne : B.Nonempty) (hK : MFI.SupportedOn S K) (hf : BHFibers.flips K ⊆ B) {g : ℝ}
    (hχ : par.ϑ (I1WRun.gSum K B S g) ≠ 0) :
    g ≠ 0 ∧ ∀ z z' : Config L, (∀ i, i ∉ B → z i = z' i) → z ≠ z' →
      |g| < |(((BHFibers.controlled B fun e => D.U B (BHFibers.slice B K e)).val * K *
          star (BHFibers.controlled B fun e => D.U B (BHFibers.slice B K e)).val) z z).re -
        (((BHFibers.controlled B fun e => D.U B (BHFibers.slice B K e)).val * K *
          star (BHFibers.controlled B fun e => D.U B (BHFibers.slice B K e)).val) z' z').re| := by
  have hlt : I1WRun.gSum K B S g < 1 / 2 := by
    by_contra h
    exact hχ (par.ϑ_zero _ (not_lt.mp h))
  have hle : ∀ (y : I1FEmb.Cfg (S \ B)) (a a' : BHFibers.Inside B), a ≠ a' →
      ¬ (g = 0 ∨ |I1WRun.lam K B S y a - I1WRun.lam K B S y a'| ≤ |g|) := by
    intro y a a' haa h
    have := one_le_gateSum_of (I1FRun.pGate B (S \ B)) g (I1WRun.lam K B S) y haa h
    have e : I1WRun.gSum K B S g =
        I1Gate.gateSum (I1FRun.pGate B (S \ B)) g (I1WRun.lam K B S) := rfl
    linarith
  obtain ⟨b0, hb0⟩ := hBne
  have h01 : (fun _ => 0 : BHFibers.Inside B) ≠ fun _ => 1 := by
    intro h
    have := congrFun h ⟨b0, hb0⟩
    exact absurd this (by decide)
  refine ⟨fun hg => hle (fun _ => 0) _ _ h01 (Or.inl hg), ?_⟩
  intro z z' hzz hne
  rw [PX.RS.controlled_conj B _ K hf]
  set e := (BHFibers.labels B z).2 with he_def
  have he : (BHFibers.labels B z').2 = e := funext fun i => (hzz i.1 i.2).symm
  have haa : (BHFibers.labels B z).1 ≠ (BHFibers.labels B z').1 := fun h =>
    hne ((BHFibers.labels B).injective (Prod.ext h he.symm))
  rw [BHFibers.entry, BHFibers.entry, ite_eq_left rfl, ite_eq_left rfl, he]
  set y : I1FEmb.Cfg (S \ B) := fun i => e ⟨i.1, (Finset.mem_sdiff.mp i.2).2⟩ with hy
  have hsl : BHFibers.slice B K e = BHFibers.slice B K (I1WRun.ctxOut B S y) := by
    refine PX.RS.slice_congr hK e _ fun i hiS => ?_
    unfold I1WRun.ctxOut
    rw [dite_eq_left (Finset.mem_sdiff.mpr ⟨hiS, i.2⟩)]
  rw [hsl]
  set H := BHFibers.slice B K (I1WRun.ctxOut B S y) with hH_def
  by_cases hH : H.IsHermitian
  · have hlam : I1WRun.lam K B S y = hH.eigenvalues := by
      unfold I1WRun.lam
      rw [dite_eq_left hH]
    set U := D.U B H
    have hU : star U.val * U.val = 1 := Unitary.coe_star_mul_self U
    obtain ⟨b, b', hbb, hb, hb'⟩ := eig_pair hH hU (D.spec B H hH) haa
    rw [← hb, ← hb', Complex.ofReal_re, Complex.ofReal_re]
    by_contra hc
    rw [not_lt] at hc
    exact hle y b b' hbb (Or.inr (by rw [hlam]; exact hc))
  · have hlam : I1WRun.lam K B S y = fun _ => 0 := by
      unfold I1WRun.lam
      rw [dite_eq_right hH]
    exact absurd (Or.inr (by rw [hlam]; simp)) (hle y _ _ haa)

theorem gapInv_step_aux (par : I1FRun.Params) (hϑ : par.ϑ = W.ϑ) (hR : I1TStep.ClockH F bs)
    (hl : I1VFrame.BirthLoc W.P Z (I1OpStep.cc (I1OpStep.commitBs c F bs)) bs)
    (hs : I1VFrame.BirthSep W.P Z (I1OpStep.cc (I1OpStep.commitBs c F bs)) bs)
    (hcS : ∀ τ : I1OpStep.TIx L bs,
      (I1OpStep.sPart L (I1OpStep.cc (I1OpStep.commitBs c F bs))).cell
        (I1OpStep.sCell (I1OpStep.cc (I1OpStep.commitBs c F bs)) bs τ) =
      clip L (I1VCompose.tS τ))
    (hG : GapInv Z.st F gt) :
    GapInv (I1TStep.gS W D c Z F bs).out.st (I1OpStep.cc (I1OpStep.commitBs c F bs))
      (I1WRun.setGates W ω o Z gt bs) := by
  intro Pc hPc
  rcases regIn_after hR hPc with ⟨hPc', hk⟩ | ⟨τ, rfl⟩
  · have hsurv := (I1TStep.keep_iff hR hPc').mp hk
    have hg : I1WRun.setGates W ω o Z gt bs Pc.iv = gt Pc.iv := by
      refine I1TStepAux.setGates_apply W ω o Z bs gt Pc.iv fun q hq e => hsurv q hq ?_
      rw [e]
      exact ⟨le_rfl, le_rfl⟩
    rw [hg, wtab_keep D hR hPc' hk]
    exact hG Pc hPc'
  · have hg : I1WRun.setGates W ω o Z gt bs (bs.get τ.1).2.1 =
        I1WRun.birthGate W ω o Z (bs.get τ.1) :=
      I1TStepAux.setGates_at W ω o Z bs gt _ (List.get_mem _ _) (I1TStep.B_unique hR τ)
    show (I1WRun.setGates W ω o Z gt bs (bs.get τ.1).2.1).1 ≠ 0 →
      (I1WRun.setGates W ω o Z gt bs (bs.get τ.1).2.1).2 ≠ 0 ∧
      ∀ z z' : Config L, (∀ i, i ∉ clip L (I1OpStep.tB τ) → z i = z' i) → z ≠ z' →
        |(I1WRun.setGates W ω o Z gt bs (bs.get τ.1).2.1).2| <
          |(wtab (I1TStep.gS W D c Z F bs).out.st (clip L (I1OpStep.tB τ)) z z).re -
            (wtab (I1TStep.gS W D c Z F bs).out.st (clip L (I1OpStep.tB τ)) z' z').re|
    rw [hg, wtab_new D hR τ, Ftab_eq D hl hs τ]
    intro hχ
    obtain ⟨-, hA⟩ := birth_supp hl hcS τ
    have hχ' : par.ϑ (I1WRun.gSum (birthOp W.P Z (I1OpStep.tC τ) (I1OpStep.tB τ))
        (clip L (I1OpStep.tB τ)) (clip L (I1VCompose.tS τ))
        (I1WRun.gB W ω o L Z.st.k (I1VCompose.tS τ))) ≠ 0 := by
      rw [hϑ]; exact hχ
    exact gap_of_gate par D τ.2 hA (hs.flips τ) hχ'

end Tables

end PX.DT
