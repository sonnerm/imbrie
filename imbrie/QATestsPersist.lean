import imbrie.QRCLSPersist
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # Persistence, grade floors and promotion used by the release argument

Adapted from QRCLS and QRCLSPersist at 455270e0. The release argument
uses the atom and ordinary record bounds on the witness run. The register
identity remains in QRCLSPersist.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCLS

open ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun QPRun QPT1Def QPT1Price QPRLT1

theorem cell_sub_wSites {L : ℕ} {Z : GState L} {R : PP.Reg} {B : PP.Iv} {d : PP.Iv} (hd : d ∈ R.cells)
    (hm : d.Meets B) : clip L d ⊆ wSites Z R B := by
  intro z hz
  refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, d, hd, ?_, hz⟩)
  refine meets_mono hm ?_
  unfold hullS
  split_ifs
  · exact ⟨min_le_left _ _, le_max_left _ _⟩
  · exact ⟨le_rfl, le_rfl⟩


/-- **`AtomPersist`** (frozen, `QRCLS_workorder.md` item 1). -/
def AtomPersist (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ),
    RowWit F par' γ L e r ω H μ j → ∀ s t : ℕ, s ≤ t →
    ∀ a : (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H s)).st.aIdx,
      ¬ ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H s)).st.atom a).IsTable →
      (∃ a' : (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)).st.aIdx,
          ¬ ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)).st.atom a').IsTable ∧
          (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H s)).st.part.phys
              ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H s)).st.atom a).book ⊆
            (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)).st.part.phys
              ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)).st.atom a').book) ∨
      ∃ d ∈ (runT F par' γ L ω μ H t).F.cells,
        (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H s)).st.part.phys
            ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H s)).st.atom a).book ⊆ clip L d

/-- **`RecPromote`** (frozen, `QRCLS_workorder.md` item 2). -/
def RecPromote (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ),
    RowWit F par' γ L e r ω H μ j → ∀ s t : ℕ, s ≤ t →
    ∀ g : (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H s)).st.ord.idx,
      ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H s)).st.ord.entry g).grade < (F.P γ).a (t + 2) →
      ∃ s' : ℕ, s < s' ∧ s' ≤ t ∧
        ∃ a : (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H s')).st.aIdx,
          ¬ ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H s')).st.atom a).IsTable ∧
          (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H s)).st.part.phys
              ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H s)).st.ord.entry g).book ⊆
            (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H s')).st.part.phys
              ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H s')).st.atom a).book

section Step
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {ω : Disorder} {μ : ℤ → Bool}
  {H : I1Hist.Hist}

/-- The completed state after the pass of clock `s`. -/
abbrev Wp (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω : Disorder) (μ : ℤ → Bool)
    (H : I1Hist.Hist) (s : ℕ) : GState L :=
  FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H s)

/-- The step datum of clock `s`. -/
abbrev Sd (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω : Disorder) (μ : ℤ → Bool)
    (H : I1Hist.Hist) (s : ℕ) : GData (Wp F par' γ L ω μ H s) :=
  stepData (F.Pr γ ω) (F.D L) (Wp F par' γ L ω μ H s)
    (cc (commitBs (cfg (WT F par' γ ω).par (runT F par' γ L ω μ H s).Y.st.k) (runT F par' γ L ω μ H s).F
      (birthsAt H s))) (birthsAt H s)

theorem runT_succ_F (s : ℕ) :
    (runT F par' γ L ω μ H (s + 1)).F =
      cc (commitBs (cfg (WT F par' γ ω).par (runT F par' γ L ω μ H s).Y.st.k) (runT F par' γ L ω μ H s).F
        (birthsAt H s)) := rfl

/-- An unassigned atom of the pass of clock `s` is an atom of the pass of clock `s + 1`, rebooked. -/
theorem atom_keep (s : ℕ) (a : (Wp F par' γ L ω μ H s).st.aIdx)
    (ha : (Sd F par' γ L ω μ H s).asgA a = none) :
    ∃ a' : (Wp F par' γ L ω μ H (s + 1)).st.aIdx,
      (Wp F par' γ L ω μ H (s + 1)).st.atom a' =
        ((Wp F par' γ L ω μ H s).st.atom a).rebook (Wp F par' γ L ω μ H s).st.part
          (Sd F par' γ L ω μ H s).part :=
  ⟨Sum.inl (Sum.inl ⟨a, ha⟩), rfl⟩

/-- An assigned atom is assigned to a birth `τ` it is booked on. -/
theorem asgA_some (s : ℕ) (a : (Wp F par' γ L ω μ H s).st.aIdx) {τ}
    (ha : (Sd F par' γ L ω μ H s).asgA a = some τ) :
    AsgAtom (Wp F par' γ L ω μ H s) (tB τ) a := by
  have h : (Sd F par' γ L ω μ H s).asgA a =
      (if h : ∃ τ : TIx L (birthsAt H s), AsgAtom (Wp F par' γ L ω μ H s) (tB τ) a then
        some (Classical.choose h) else none) := rfl
  rw [h] at ha
  split_ifs at ha with hex
  · have := Option.some.inj ha
    rw [← this]
    exact Classical.choose_spec hex

variable {e : CD.Key} {r : RowKey} {j : ℕ}

theorem clockH_runT (hW : RowWit F par' γ L e r ω H μ j) (s : ℕ) :
    I1TStep.ClockH (runT F par' γ L ω μ H s).F (birthsAt H s) := by
  rw [(runT_kF hW s).2]
  exact I1TAdm.clockH_of_adm (GF.adm_of_admC hW.2.1).1 s

/-- **Cells coarsen**: a stored cell of the witness's register at clock `s` lies in one at clock `s + 1`. -/
theorem cells_coarsen (s : ℕ) {d : PP.Iv} (hd : d ∈ (runT F par' γ L ω μ H s).F.cells) :
    ∃ d' ∈ (runT F par' γ L ω μ H (s + 1)).F.cells, d.Sub d' := by
  rw [runT_succ_F, cc_cells]
  exact I1TAdm.commitBs_cells_sub _ _ _ d hd

/-- **One step of `AtomPersist`.** -/
theorem atom_step (hW : RowWit F par' γ L e r ω H μ j) (s : ℕ) (a : (Wp F par' γ L ω μ H s).st.aIdx)
    (hnt : ¬ ((Wp F par' γ L ω μ H s).st.atom a).IsTable) :
    (∃ a' : (Wp F par' γ L ω μ H (s + 1)).st.aIdx,
        ¬ ((Wp F par' γ L ω μ H (s + 1)).st.atom a').IsTable ∧
        (Wp F par' γ L ω μ H s).st.part.phys ((Wp F par' γ L ω μ H s).st.atom a).book ⊆
          (Wp F par' γ L ω μ H (s + 1)).st.part.phys ((Wp F par' γ L ω μ H (s + 1)).st.atom a').book) ∨
      ∃ d ∈ (runT F par' γ L ω μ H (s + 1)).F.cells,
        (Wp F par' γ L ω μ H s).st.part.phys ((Wp F par' γ L ω μ H s).st.atom a).book ⊆ clip L d := by
  cases hA : (Sd F par' γ L ω μ H s).asgA a with
  | none =>
    left
    obtain ⟨a', ha'⟩ := atom_keep s a hA
    refine ⟨a', ?_, ?_⟩
    · rw [ha']
      exact hnt
    · rw [ha']
      exact Partition.phys_subset_rebook (Wp F par' γ L ω μ H s).st.part (Sd F par' γ L ω μ H s).part _
  | some τ =>
    right
    have hasg := asgA_some s a hA
    have h1 := phys_sub_wSites (R := (runT F par' γ L ω μ H s).F) hasg hnt
    have h2 := wSites_sub_tS_of_mem hW (t := s) τ (List.get_mem _ _)
    refine ⟨I1VCompose.tS τ, ?_, h1.trans h2⟩
    rw [runT_succ_F, cc_cells]
    exact I1TAdm.guard_mem_commitBs _ _ _ (I1TAdm.guards_notSub (clockH_runT hW s)) _ (List.get_mem _ _)

/-- **`AtomPersist`** (item 1): induction on `t`. -/
theorem atomPersist (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : AtomPersist F par' γ := by
  intro L e r ω H μ j hW s t hst a hnt
  induction t, hst using Nat.le_induction with
  | base =>
    left
    exact ⟨a, hnt, subset_rfl⟩
  | succ t hst ih =>
    rcases ih with ⟨a', hnt', hsub⟩ | ⟨d, hd, hsub⟩
    · rcases atom_step hW t a' hnt' with ⟨a'', hnt'', hsub'⟩ | ⟨d, hd, hsub'⟩
      · exact Or.inl ⟨a'', hnt'', hsub.trans hsub'⟩
      · exact Or.inr ⟨d, hd, hsub.trans hsub'⟩
    · obtain ⟨d', hd', hdd⟩ := cells_coarsen t hd
      exact Or.inr ⟨d', hd', hsub.trans (clip_mono hdd)⟩

/-! ## Floors (J4 for ordinary records) along the witness's run -/

section Floor
variable {Cc θ0 β' : ℝ} {Kc : Count.Consts}

/-- (J4) for the ordinary records of the start of the witness's run. -/
theorem floor_start (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : RowWit F par' γ L e r ω H μ j) (i : (runT F par' γ L ω μ H 0).Y.st.ord.idx) :
    (F.Pr γ ω).a 1 ≤ ((runT F par' γ L ω μ H 0).Y.st.ord.entry i).grade := by
  obtain ⟨hu, hA, hμ, -⟩ := hW
  obtain ⟨hY, -, hP, -⟩ := QUDRSupp.hyp_pr hL hu
  have hμ' : SB.mask (F.n γ) ω = μ := hμ
  subst hμ'
  have hI := FC.startY_inv_of hY 0 L (F.plus L)
  have est : (FC.fstartY (F.Pr γ ω) (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)).st =
      (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L)).st := by
    rw [← FC.strip_startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L)]
    rfl
  have h4 := hI.inv.wf.j4.ord
  have key : ∀ (X X' : PX.State L), X = X' →
      (∀ i : X'.ord.idx, (F.Pr γ ω).a X'.k ≤ (X'.ord.entry i).grade) →
      ∀ i : X.ord.idx, (F.Pr γ ω).a X.k ≤ (X.ord.entry i).grade := by
    intro X X' hX
    subst hX
    exact id
  exact key _ _ est h4 i

end Floor

end Step

/-! ## The floor after the completed pass (any state, primitive, refusal) -/

section PassFloor
variable {L : ℕ}

theorem accIx_short (P : Params) (X : State L) (π : I1WPass.Prim X) (lng : X.ord.idx → Prop)
    (a : FC.AccIx P X π lng) : a.1.1 ∈ FC.short P X π lng := by
  have h := a.2
  unfold FC.accSet at h
  obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.1 h
  obtain ⟨t, -, ht⟩ := Finset.mem_image.1 hx
  rw [← ht] at *
  exact hi

theorem short_sub_sel (P : Params) (X : State L) (π : I1WPass.Prim X) (lng : X.ord.idx → Prop)
    {i : X.ord.idx} (h : i ∈ FC.short P X π lng) : i ∈ Weak.sel P X :=
  (Finset.mem_filter.1 h).1

/-- **(J4) for the ordinary records after the completed pass**: grade `≥ b_k`. -/
theorem floor_cpassC (P : Params) (hP : P.Valid) (Y : GState L) (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) (hG : Y.st.GradedFinite)
    (h : ∀ i, P.a Y.st.k ≤ (Y.st.ord.entry i).grade) :
    ∀ g : (FC.cpassC P Y π lng).st.ord.idx,
      P.b Y.st.k ≤ ((FC.cpassC P Y π lng).st.ord.entry g).grade := by
  have hfl : ∀ i : Y.st.ord.idx, i ∉ Weak.sel P Y.st → P.b Y.st.k ≤ (Y.st.ord.entry i).grade := by
    intro i hi
    rw [WeakA.mem_sel_iff P hG] at hi
    have h1 := h i
    unfold Weak.selSet at hi
    simp only [Set.mem_ofPred_eq, not_and, not_lt] at hi
    exact hi h1
  have hsel : ∀ i : Y.st.ord.idx, i ∈ Weak.sel P Y.st → P.a Y.st.k ≤ (Y.st.ord.entry i).grade :=
    fun i hi => (WeakA.mem_selSet_of_mem_sel P hi).1
  rintro (⟨i, hi⟩ | ⟨⟨m, ⟨⟨s, f⟩, hm, hret⟩⟩, hk⟩)
  · exact hfl i hi
  · change P.b Y.st.k ≤ (Y.st.ord.entry s.1.1).grade + ∑ i, Weak.tGrade P Y.st (f i).1.1 (f i).1.2
    by_cases hs : s.1.1 ∈ Weak.sel P Y.st
    · have h1 := hsel _ hs
      have h2 : Weak.tGrade P Y.st (f ⟨0, hm⟩).1.1 (f ⟨0, hm⟩).1.2 ≤
          ∑ i, Weak.tGrade P Y.st (f i).1.1 (f i).1.2 :=
        Finset.single_le_sum (f := fun i => Weak.tGrade P Y.st (f i).1.1 (f i).1.2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have h3 : P.ashell Y.st.k ≤ Weak.tGrade P Y.st (f ⟨0, hm⟩).1.1 (f ⟨0, hm⟩).1.2 :=
        (Weak.ashell_le_reset' P Y.st hP
          (hsel _ (short_sub_sel P Y.st π lng (accIx_short P Y.st π lng _)))).trans
          (Weak.reset_le_tGrade P Y.st _ _)
      have h4 := hP.a_step Y.st.k
      unfold Params.b
      omega
    · have := hfl _ hs
      omega

/-- **(J4) for the ordinary records after the step**: carried records keep their grade, released pending
records have grade `≥ b_k` (the definition of `rel`). -/
theorem floor_stepData (P : Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (h : ∀ g : Z.st.ord.idx, P.b Z.st.k ≤ (Z.st.ord.entry g).grade) :
    ∀ i : (stepData P D Z R' bs).out.st.ord.idx,
      P.a ((stepData P D Z R' bs).out.st.k) ≤ ((stepData P D Z R' bs).out.st.ord.entry i).grade := by
  rintro (i | ⟨q, hq1, hq2⟩)
  · exact h i
  · have hq : (stepData P D Z R' bs).rel q = true := hq2
    have h1 : P.b Z.st.k ≤ (Z.st.pend.entry q).grade := by
      have : (decide (P.b Z.st.k ≤ (Z.st.pend.entry q).grade) && sRet Z bs (Z.orig q)) = true := hq
      simpa using (Bool.and_eq_true_iff.1 this).1
    exact h1

end PassFloor

section RunFloor
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {ω : Disorder} {μ : ℤ → Bool}
  {H : I1Hist.Hist} {e : CD.Key} {r : RowKey} {j : ℕ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}

/-- **The floor at every clock of the witness's run (before the pass).** -/
theorem floorY (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : RowWit F par' γ L e r ω H μ j) (s : ℕ) :
    ∀ i : (runT F par' γ L ω μ H s).Y.st.ord.idx,
      (F.Pr γ ω).a (s + 1) ≤ ((runT F par' γ L ω μ H s).Y.st.ord.entry i).grade := by
  have hV : (F.Pr γ ω).Valid := PX.SJ.withRq_valid F.bp (F.P γ) ω 0 hL.valid
  induction s with
  | zero => exact floor_start hL hW
  | succ s ih =>
    have hk := (runT_kF hW s).1
    have hG := QULj.gf_runT F par' γ hL.valid L ω μ H (I1Hist.Ordered.sorted (GF.adm_of_admC hW.2.1).2) s
    have h1 : ∀ i, (F.Pr γ ω).a (runT F par' γ L ω μ H s).Y.st.k ≤
        ((runT F par' γ L ω μ H s).Y.st.ord.entry i).grade := fun i => by rw [hk]; exact ih i
    have h2 := floor_cpassC (F.Pr γ ω) hV (runT F par' γ L ω μ H s).Y
      (I1WTRun.compPrimT par' (F.Pr γ ω) (runT F par' γ L ω μ H s).F (runT F par' γ L ω μ H s).gt
        (runT F par' γ L ω μ H s).Y.st)
      (I1JPass.IsLongF (F.Pr γ ω) (runT F par' γ L ω μ H s).Y.st) hG h1
    have h3 := floor_stepData (F.Pr γ ω) (F.D L) (Wp F par' γ L ω μ H s)
      (cc (commitBs (cfg (WT F par' γ ω).par (runT F par' γ L ω μ H s).Y.st.k)
        (runT F par' γ L ω μ H s).F (birthsAt H s))) (birthsAt H s) h2
    intro i
    have h4 : (runT F par' γ L ω μ H (s + 1)).Y.st.k = s + 1 + 1 := (runT_kF hW (s + 1)).1
    rw [← h4]
    exact h3 i

/-- **The floor after the pass of clock `s`**: ordinary records have grade `≥ a_{s+2}`. -/
theorem floorZ (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : RowWit F par' γ L e r ω H μ j) (s : ℕ) :
    ∀ g : (Wp F par' γ L ω μ H s).st.ord.idx,
      (F.Pr γ ω).a (s + 2) ≤ ((Wp F par' γ L ω μ H s).st.ord.entry g).grade := by
  have hV : (F.Pr γ ω).Valid := PX.SJ.withRq_valid F.bp (F.P γ) ω 0 hL.valid
  have hk := (runT_kF hW s).1
  have hG := QULj.gf_runT F par' γ hL.valid L ω μ H (I1Hist.Ordered.sorted (GF.adm_of_admC hW.2.1).2) s
  have h1 : ∀ i, (F.Pr γ ω).a (runT F par' γ L ω μ H s).Y.st.k ≤
      ((runT F par' γ L ω μ H s).Y.st.ord.entry i).grade := fun i => by rw [hk]; exact floorY hL hW s i
  have h2 := floor_cpassC (F.Pr γ ω) hV (runT F par' γ L ω μ H s).Y
      (I1WTRun.compPrimT par' (F.Pr γ ω) (runT F par' γ L ω μ H s).F (runT F par' γ L ω μ H s).gt
        (runT F par' γ L ω μ H s).Y.st)
      (I1JPass.IsLongF (F.Pr γ ω) (runT F par' γ L ω μ H s).Y.st) hG h1
  intro g
  have := h2 g
  rw [hk] at this
  exact this

end RunFloor

/-! ## Promotion -/

section Promote
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {ω : Disorder} {μ : ℤ → Bool}
  {H : I1Hist.Hist} {e : CD.Key} {r : RowKey} {j : ℕ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}

/-- **One step of `RecPromote`**: an ordinary record of the pass of clock `s` is carried by the step; at the
pass of clock `s + 1` it is promoted (no refusal), or it stays ordinary with the same grade and a booking
whose physical sites contain the old ones. -/
theorem rec_step (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : RowWit F par' γ L e r ω H μ j) (s : ℕ) (g : (Wp F par' γ L ω μ H s).st.ord.idx) :
    (∃ a : (Wp F par' γ L ω μ H (s + 1)).st.aIdx,
        ¬ ((Wp F par' γ L ω μ H (s + 1)).st.atom a).IsTable ∧
        (Wp F par' γ L ω μ H s).st.part.phys ((Wp F par' γ L ω μ H s).st.ord.entry g).book ⊆
          (Wp F par' γ L ω μ H (s + 1)).st.part.phys ((Wp F par' γ L ω μ H (s + 1)).st.atom a).book) ∨
      ∃ g' : (Wp F par' γ L ω μ H (s + 1)).st.ord.idx,
        ((Wp F par' γ L ω μ H (s + 1)).st.ord.entry g').grade =
          ((Wp F par' γ L ω μ H s).st.ord.entry g).grade ∧
        (Wp F par' γ L ω μ H s).st.part.phys ((Wp F par' γ L ω μ H s).st.ord.entry g).book ⊆
          (Wp F par' γ L ω μ H (s + 1)).st.part.phys ((Wp F par' γ L ω μ H (s + 1)).st.ord.entry g').book := by
  have hsub : (Wp F par' γ L ω μ H s).st.part.phys ((Wp F par' γ L ω μ H s).st.ord.entry g).book ⊆
      (runT F par' γ L ω μ H (s + 1)).Y.st.part.phys
        ((runT F par' γ L ω μ H (s + 1)).Y.st.ord.entry (Sum.inl g)).book :=
    Partition.phys_subset_rebook (Wp F par' γ L ω μ H s).st.part (Sd F par' γ L ω μ H s).part _
  by_cases hsel : (Sum.inl g : (runT F par' γ L ω μ H (s + 1)).Y.st.ord.idx) ∈
      Weak.sel (F.Pr γ ω) (runT F par' γ L ω μ H (s + 1)).Y.st
  · left
    have hsh := QUSw.mem_short_rowWit hL hW (s + 1) hsel
    refine ⟨Sum.inr ⟨_, hsh⟩, ?_, hsub⟩
    rintro ⟨K, ρ, hK⟩
    change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hK
    cases hK
  · right
    exact ⟨Sum.inl ⟨_, hsel⟩, rfl, hsub⟩

/-- **The induction of `RecPromote`**, with `t = s + m`. -/
theorem rec_promote_aux (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : RowWit F par' γ L e r ω H μ j) (m : ℕ) :
    ∀ (s : ℕ) (g : (Wp F par' γ L ω μ H s).st.ord.idx),
      ((Wp F par' γ L ω μ H s).st.ord.entry g).grade < (F.Pr γ ω).a (s + m + 2) →
      ∃ s' : ℕ, s < s' ∧ s' ≤ s + m ∧
        ∃ a : (Wp F par' γ L ω μ H s').st.aIdx,
          ¬ ((Wp F par' γ L ω μ H s').st.atom a).IsTable ∧
          (Wp F par' γ L ω μ H s).st.part.phys ((Wp F par' γ L ω μ H s).st.ord.entry g).book ⊆
            (Wp F par' γ L ω μ H s').st.part.phys ((Wp F par' γ L ω μ H s').st.atom a).book := by
  induction m with
  | zero =>
    intro s g hg
    exact absurd (floorZ hL hW s g) (not_le.2 hg)
  | succ m ih =>
    intro s g hg
    rcases rec_step hL hW s g with ⟨a, hnt, hsub⟩ | ⟨g', hgr, hsub⟩
    · exact ⟨s + 1, Nat.lt_succ_self _, by omega, a, hnt, hsub⟩
    · have hg' : ((Wp F par' γ L ω μ H (s + 1)).st.ord.entry g').grade <
          (F.Pr γ ω).a (s + 1 + m + 2) := by
        rw [hgr, show s + 1 + m + 2 = s + (m + 1) + 2 by omega]
        exact hg
      obtain ⟨s', h1, h2, a, hnt, hsub'⟩ := ih (s + 1) g' hg'
      exact ⟨s', by omega, by omega, a, hnt, hsub.trans hsub'⟩

/-- **`RecPromote`** (item 2), under the legality hypotheses of the family at `γ` (no refusal and the floor
need them: for an arbitrary `RuleFam` the statement is not provable, see the log). -/
theorem recPromote_of_legal (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) :
    RecPromote F par' γ := by
  intro L e r ω H μ j hW s t hst g hg
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hst
  exact rec_promote_aux hL hW m s g hg

end Promote

end QRCLS
