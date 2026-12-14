import imbrie.QRS4CInv
import imbrie.QUNvBudRun
import imbrie.QUNvRoute
import imbrie.I1OpStep
import imbrie.I1RLDefs
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QUNearDef
import imbrie.QUNearStep
import imbrie.QUNvNF
import imbrie.QUNvRun
import imbrie.QUNvStep
import imbrie.QUO2aRun
import imbrie.QUP4Mat

/-! # QRS4CStep · the repaired generic step leaf `SampStepLemma'` (with `0 ≤ ε ≤ 1`, `0 ≤ us`)

New file; log `imbrie/QR_S4C_log.md` (section "SampStepLemma' (repaired)"). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace QRS4C

open MBL Matrix ImbrieModel PX PX.PW I1RLDefs I1OpStep QUNear QUNv QPRun QPT1Price QUO2aRun QUP4Mat

/-- `SampStepLemma` with `0 ≤ ε ≤ 1` and `0 ≤ us` (needed for `aSupp` growth under rebooking). -/
def SampStepLemma' : Prop :=
  ∀ {L : ℕ} {Z Z' : GState L} {P P' : Params} (hm : I1QNat.SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg)
    (bs : List QUO2aRun.Trip) (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)
    (W ε us Ct : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (σ σ' : Sec),
    (∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs tr).tCore τ)
      ((QUO2aRun.stepDataT P Z R' bs tr).Atab τ) c).IsHermitian) →
    (∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs tr).tCore τ)
      ((QUO2aRun.stepDataT P' Z' R' bs tr).Atab τ) c).IsHermitian) →
    (∃ Sq : TIx L bs → Finset Z.st.pend.idx,
      (∀ τ q, (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ → q ∈ Sq τ) ∧
      ∀ τ, ∀ c ∈ S,
        ∑ j ∈ Finset.univ.filter (fun j => (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ),
            QPS2.env W ε us (tW Ct (Z.st.atom j)) (Z.st.atom j).grade 0 (sFloor (φ c) (aSupp Z j)) +
          ∑ q ∈ Sq τ, QPS2.env W ε us (Z.st.pend.entry q).weight (Z.st.pend.entry q).grade 0
            (φ c (Z.st.pend.entry q).anchor) ≤
        QPS2.env W ε us (Ct * ((QUO2aRun.stepDataT P Z R' bs tr).tCore τ).card) 0 0
          (sFloor (φ c) ((QUO2aRun.stepDataT P Z R' bs tr).part.phys {(QUO2aRun.stepDataT P Z R' bs tr).tCell τ} ∪
            (QUO2aRun.stepDataT P Z R' bs tr).tCore τ))) →
    σ.a + σ.p ≤ σ'.a → σ.o + σ.p ≤ σ'.o → σ.p ≤ σ'.p →
    SampInvE W ε us Ct S φ dv σ e → SampInvE W ε us Ct S φ dv σ' (stepIsoU hm e hne hne' R' bs tr tr cn)

/-- `SampStepLemma'` with also `0 ≤ W`. `SampStepLemma'` itself is not provable (a counterexample needs
`W < 0`, see the log): the unassigned atom `j` needs `ua ≤ env_new` from `0 ≤ ua ≤ env_old`, and
`env_old ≤ env_new` is antitonicity in the floor, which needs `0 ≤ W |α|`. -/
def SampStepLemmaW : Prop :=
  ∀ {L : ℕ} {Z Z' : GState L} {P P' : Params} (hm : I1QNat.SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg)
    (bs : List QUO2aRun.Trip) (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)
    (W ε us Ct : ℝ) (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) {κ : Type} (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (σ σ' : Sec),
    (∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs tr).tCore τ)
      ((QUO2aRun.stepDataT P Z R' bs tr).Atab τ) c).IsHermitian) →
    (∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs tr).tCore τ)
      ((QUO2aRun.stepDataT P' Z' R' bs tr).Atab τ) c).IsHermitian) →
    (∃ Sq : TIx L bs → Finset Z.st.pend.idx,
      (∀ τ q, (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ → q ∈ Sq τ) ∧
      ∀ τ, ∀ c ∈ S,
        ∑ j ∈ Finset.univ.filter (fun j => (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ),
            QPS2.env W ε us (tW Ct (Z.st.atom j)) (Z.st.atom j).grade 0 (sFloor (φ c) (aSupp Z j)) +
          ∑ q ∈ Sq τ, QPS2.env W ε us (Z.st.pend.entry q).weight (Z.st.pend.entry q).grade 0
            (φ c (Z.st.pend.entry q).anchor) ≤
        QPS2.env W ε us (Ct * ((QUO2aRun.stepDataT P Z R' bs tr).tCore τ).card) 0 0
          (sFloor (φ c) ((QUO2aRun.stepDataT P Z R' bs tr).part.phys {(QUO2aRun.stepDataT P Z R' bs tr).tCell τ} ∪
            (QUO2aRun.stepDataT P Z R' bs tr).tCore τ))) →
    σ.a + σ.p ≤ σ'.a → σ.o + σ.p ≤ σ'.o → σ.p ≤ σ'.p →
    SampInvE W ε us Ct S φ dv σ e → SampInvE W ε us Ct S φ dv σ' (stepIsoU hm e hne hne' R' bs tr tr cn)

/-- The floor of a larger support is smaller (the empty support stays empty). -/
theorem sFloor_anti {L : ℕ} (ψ : Fin L → ℝ) {K K' : Finset (Fin L)} (h : K ⊆ K')
    (h0 : K = ∅ → K' = ∅) : sFloor ψ K' ≤ sFloor ψ K := by
  unfold sFloor
  by_cases hK : K.Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hK), dite_eq_left_of_eq_true (eq_true (hK.mono h))]
    exact Finset.inf'_mono ψ h hK
  · have h1 : K = ∅ := Finset.not_nonempty_iff_eq_empty.1 hK
    rw [dite_eq_right_of_eq_false (eq_false hK), dite_eq_right_of_eq_false (eq_false (by rw [h0 h1]; simp))]

/-- env is antitone in the floor. -/
theorem env_anti {W ε us α : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) (p Pb : ℕ)
    {φ φ' : ℝ} (h : φ' ≤ φ) : QPS2.env W ε us α p Pb φ ≤ QPS2.env W ε us α p Pb φ' := by
  unfold QPS2.env
  have hx : 0 ≤ us * max (max (p : ℝ) (Pb : ℝ)) φ' :=
    mul_nonneg hus (((Nat.cast_nonneg p).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hle : us * max (max (p : ℝ) (Pb : ℝ)) φ' ≤ us * max (max (p : ℝ) (Pb : ℝ)) φ :=
    mul_le_mul_of_nonneg_left (max_le_max le_rfl h) hus
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' hε hε1 hx hle)
    (mul_nonneg hW (abs_nonneg _))

/-- The support of a carried (unassigned) atom contains the old support, and is empty only if the old one
was. -/
theorem aSupp_out_inl {L : ℕ} {Z : GState L} {P : Params} {R' : PP.Reg} {bs : List QUO2aRun.Trip}
    {tr : Fin bs.length → unitaryGroup (Config L) ℂ} {cn : TIx L bs → Bool}
    (j : {j // (QUO2aRun.stepDataT P Z R' bs tr).asgA j = none}) :
    aSupp Z j.1 ⊆ aSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn) (Sum.inl j) ∧
      (aSupp Z j.1 = ∅ →
        aSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn) (Sum.inl j) = ∅) := by
  have hpm : Z.st.part.phys (Z.st.atom j.1).book ⊆
      (QUO2aRun.stepDataT P Z R' bs tr).part.phys
        (Z.st.part.rebook (QUO2aRun.stepDataT P Z R' bs tr).part (Z.st.atom j.1).book) :=
    Z.st.part.phys_subset_rebook _ _
  refine ⟨Finset.union_subset_union hpm subset_rfl, fun h0 => ?_⟩
  have h1 : Z.st.part.phys (Z.st.atom j.1).book = ∅ := Finset.subset_empty.1
    (h0 ▸ Finset.subset_union_left)
  have h2 : kindSupp (Z.st.atom j.1).kind = ∅ := Finset.subset_empty.1
    (h0 ▸ Finset.subset_union_right)
  show (QUO2aRun.stepDataT P Z R' bs tr).part.phys
      (Z.st.part.rebook (QUO2aRun.stepDataT P Z R' bs tr).part (Z.st.atom j.1).book) ∪
      kindSupp (Z.st.atom j.1).kind = ∅
  rw [h2, Finset.union_empty]
  unfold Partition.rebook
  rw [h1]
  have : (QUO2aRun.stepDataT P Z R' bs tr).part.meeting (∅ : Finset (Fin L)) = ∅ := by
    unfold Partition.meeting
    simp
  rw [this]
  unfold Partition.phys
  simp

theorem out_inr_kind {L : ℕ} {Z : GState L} {P : Params} {R' : PP.Reg} {bs : List QUO2aRun.Trip}
    {tr : Fin bs.length → unitaryGroup (Config L) ℂ} (cn : TIx L bs → Bool)
    (τ : (QUO2aRun.stepDataT P Z R' bs tr).tIdx) :
    ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.atom (Sum.inr τ)).kind =
        .table ((QUO2aRun.stepDataT P Z R' bs tr).tCore τ) ((QUO2aRun.stepDataT P Z R' bs tr).rho τ) ∧
      ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.atom (Sum.inr τ)).book =
        {(QUO2aRun.stepDataT P Z R' bs tr).tCell τ} := by
  simp only [QUO2aRun.outR, QUO2aRun.outStR, QUO2aRun.outAtom]
  cases cn τ <;> exact ⟨rfl, rfl⟩

/-- The envelope of a new table. -/
theorem env_out_inr {L : ℕ} {Z : GState L} {P : Params} {R' : PP.Reg} {bs : List QUO2aRun.Trip}
    {tr : Fin bs.length → unitaryGroup (Config L) ℂ} (cn : TIx L bs → Bool)
    (τ : (QUO2aRun.stepDataT P Z R' bs tr).tIdx) (W ε us Ct : ℝ) (ψ : Fin L → ℝ) :
    QPS2.env W ε us (tW Ct ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.atom (Sum.inr τ)))
        ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.atom (Sum.inr τ)).grade 0
        (sFloor ψ (aSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn) (Sum.inr τ))) =
      QPS2.env W ε us (Ct * ((QUO2aRun.stepDataT P Z R' bs tr).tCore τ).card) 0 0
        (sFloor ψ ((QUO2aRun.stepDataT P Z R' bs tr).part.phys
          {(QUO2aRun.stepDataT P Z R' bs tr).tCell τ} ∪ (QUO2aRun.stepDataT P Z R' bs tr).tCore τ)) := by
  obtain ⟨hk, hb⟩ := out_inr_kind (P := P) (R' := R') (tr := tr) cn τ
  have h1 : tW Ct ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.atom (Sum.inr τ)) =
      Ct * ((QUO2aRun.stepDataT P Z R' bs tr).tCore τ).card := by
    unfold tW; rw [hk]
  have h2 : ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.atom (Sum.inr τ)).grade = 0 := by
    unfold PX.Atom.grade; rw [hk]
  have h3 : aSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn) (Sum.inr τ) =
      (QUO2aRun.stepDataT P Z R' bs tr).part.phys {(QUO2aRun.stepDataT P Z R' bs tr).tCell τ} ∪
        (QUO2aRun.stepDataT P Z R' bs tr).tCore τ := by
    unfold aSupp
    rw [hk]
    exact congrArg (fun B => (QUO2aRun.stepDataT P Z R' bs tr).part.phys B ∪ _) hb
  rw [h1, h2, h3]

/-- Fibre sums commute with the column sum (the two decidability instances may differ). -/
theorem ite_sum_comm {ι κ : Type*} [Fintype ι] (S : Finset κ) (p : ι → Prop)
    (i1 i2 : ∀ j, Decidable (p j)) (f : κ → ι → ℝ) (dv : κ → ℝ) :
    (∑ j, @ite ℝ (p j) (i1 j) (∑ c ∈ S, f c j * dv c) 0) =
      ∑ c ∈ S, (∑ j, @ite ℝ (p j) (i2 j) (f c j) 0) * dv c := by
  calc (∑ j, @ite ℝ (p j) (i1 j) (∑ c ∈ S, f c j * dv c) 0)
      = ∑ j, ∑ c ∈ S, (@ite ℝ (p j) (i2 j) (f c j) 0) * dv c :=
        Finset.sum_congr rfl fun j _ => by
          by_cases hj : p j
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)]
            exact Finset.sum_congr rfl fun c _ => by rw [ite_eq_left_of_eq_true _ _ (eq_true hj)]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
            exact (Finset.sum_eq_zero fun c _ => by rw [ite_eq_right_of_eq_false _ _ (eq_false hj), zero_mul]).symm
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm

/-- A sum over an injective image is bounded by the bound of all finite sums. -/
theorem sum_le_of_inj {α β : Type*} (f : β → ℝ) (g : α → β) (hg : Function.Injective g)
    (s : Finset α) (B : ℝ) (h : ∀ t : Finset β, ∑ y ∈ t, f y ≤ B) : ∑ x ∈ s, f (g x) ≤ B := by
  rw [← Finset.sum_image (fun a _ b _ hab => hg hab)]
  exact h _

theorem sum_sumElim_le {α β : Type*} (f : α → ℝ) (g : β → ℝ) (s : Finset (α ⊕ β)) (B C : ℝ)
    (hf : ∀ t : Finset α, ∑ x ∈ t, f x ≤ B) (hg : ∀ t : Finset β, ∑ x ∈ t, g x ≤ C) :
    ∑ x ∈ s, Sum.elim f g x ≤ B + C := by
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  exact add_le_add (hf _) (hg _)

theorem sampStepLemmaW : SampStepLemmaW := by
  intro L Z Z' P P' hm e hne hne' R' bs tr cn W ε us Ct hW hε hε1 hus κ S φ dv σ σ' hH hH' hAsg h1 h2 h3 hinv
  obtain ⟨ua, uo, up, hua, huo, hup, hI1a, hI1o, hI1p, hI2a, hI2o, hI2p, hI3a, hI3o, hI3p⟩ := hinv
  obtain ⟨Sq, hSa, hSb⟩ := hAsg
  classical
  let pq : Z.st.pend.idx → PSub (UL L) Z := fun q => ⟨q, Finset.subset_univ _, hne q⟩
  obtain ⟨A, hAm⟩ : ∃ A : (QUO2aRun.stepDataT P Z R' bs tr).tIdx → Finset Z.st.pend.idx,
      ∀ τ q, q ∈ A τ ↔ q ∈ Sq τ ∧ (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ :=
    ⟨fun τ => @Finset.filter _ (fun q => (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ)
      (fun _ => Classical.propDecidable _) (Sq τ), fun τ q => by simp⟩
  have hA : ∀ (τ : (QUO2aRun.stepDataT P Z R' bs tr).tIdx) q,
      (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ → q ∈ A τ :=
    fun τ q h => (hAm τ q).2 ⟨hSa τ q h, h⟩
  have hT0 := QUNv.tall_common (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs tr
  have hT : ((QUO2aRun.stepDataT P' Z' R' bs tr).Tall : Op L) =
      ((QUO2aRun.stepDataT P Z R' bs tr).Tall : Op L) :=
    sub_eq_zero.1 (norm_le_zero_iff.1 hT0)
  have key := QUNv.step_item hm e hne hne' R' bs tr tr cn
    (ηa := fun j => ∑ c ∈ S, ua c j * dv c) hI1a
    (ηp := fun q => ∑ c ∈ S, up c (pq q) * dv c) (fun q => hI1p (pq q)) hH hH' A hA
    (δT := 0) (QUNv.tall_common (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs tr)
    (κo := fun i => ∑ c ∈ S, uo c i * dv c)
    (fun i => by
      rw [hT]
      exact (conj_sub_le (Subtype.prop _) _ _).trans (hI1o i))
    (κp := fun q => ∑ c ∈ S, up c (pq q) * dv c)
    (fun q => by
      rw [hT]
      exact (conj_sub_le (Subtype.prop _) _ _).trans (hI1p (pq q)))
  have hAsub : ∀ τ, A τ ⊆ Sq τ := fun τ q hq => ((hAm τ q).1 hq).1
  have hAasg : ∀ τ q, q ∈ A τ → (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ :=
    fun τ q hq => ((hAm τ q).1 hq).2
  refine ⟨fun c x => Sum.elim (fun j => ua c j.1)
      (fun τ => (∑ j, if (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ then ua c j else 0) +
        ∑ q ∈ A τ, up c (pq q)) x,
    fun c x => Sum.elim (fun i => uo c i) (fun q => up c (pq q.1)) x,
    fun c s => up c (pq s.1.1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ua' ≥ 0
    intro c x
    rcases x with j | τ
    · exact hua c j.1
    · exact add_nonneg (Finset.sum_nonneg fun j _ => by split_ifs; exacts [hua c j, le_rfl])
        (Finset.sum_nonneg fun q _ => hup c _)
  · intro c x
    rcases x with i | q
    · exact huo c i
    · exact hup c _
  · intro c s
    exact hup c _
  · -- (I1) atoms
    rintro (j | τ)
    · have h := key.atom ⟨Sum.inl j, Finset.subset_univ _⟩
      simp only [sub_zero] at h
      exact h
    · have h := key.atom ⟨Sum.inr τ, Finset.subset_univ _⟩
      simp only [sub_zero] at h
      refine h.trans (le_of_eq ?_)
      show QUNv.tabB P Z R' bs tr cn _ _ A 0 τ = _
      unfold QUNv.tabB QUNv.asgB
      simp only [mul_zero, ite_self, add_zero]
      show _ = ∑ c ∈ S, ((∑ j, if (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ then ua c j else 0) +
        ∑ q ∈ A τ, up c (pq q)) * dv c
      rw [Finset.sum_congr rfl fun c _ => add_mul _ _ _, Finset.sum_add_distrib]
      congr 1
      · exact ite_sum_comm S _ _ _ (fun c j => ua c j) dv
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
  · -- (I1) ord
    rintro (i | q)
    · have h := key.ord ⟨Sum.inl i, Finset.subset_univ _⟩
      exact h
    · have h := key.ord ⟨Sum.inr q, Finset.subset_univ _⟩
      exact h
  · -- (I1) pend
    intro s
    exact key.pend s
  · -- (I2) atoms
    intro c hc x
    rcases x with j | τ
    · refine (hI2a c hc j.1).trans ?_
      have hs := aSupp_out_inl (cn := cn) j
      exact env_anti hW hε hε1 hus _ _ (sFloor_anti (φ c) hs.1 hs.2)
    · have hSb' := hSb τ c hc
      have hR := env_out_inr (P := P) (Z := Z) (R' := R') (bs := bs) (tr := tr) cn τ W ε us Ct (φ c)
      show (∑ j, if (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ then ua c j else 0) +
        ∑ q ∈ A τ, up c (pq q) ≤ _
      rw [hR]
      refine le_trans ?_ hSb'
      refine add_le_add ?_ ?_
      · rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hj), ite_eq_left_of_eq_true _ _ (eq_true hj)]
          exact hI2a c hc j
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hj), ite_eq_right_of_eq_false _ _ (eq_false hj)]
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (hAsub τ) fun q _ _ => hup c (pq q)) ?_
        exact Finset.sum_le_sum fun q _ => hI2p c hc (pq q)
  · -- (I2) ord
    intro c hc x
    rcases x with i | q
    · exact hI2o c hc i
    · exact hI2p c hc (pq q.1)
  · -- (I2) pend
    intro c hc s
    exact hI2p c hc (pq s.1.1)
  · -- (I3) atoms
    intro c hc
    have hApend : ∑ τ, ∑ q ∈ A τ, up c (pq q) ≤ σ.p := by
      have hdisj : ((Finset.univ : Finset (QUO2aRun.stepDataT P Z R' bs tr).tIdx) : Set _).PairwiseDisjoint A := by
        intro τ1 _ τ2 _ hne
        refine Finset.disjoint_left.2 fun q h1 h2 => hne ?_
        exact Option.some_injective _ ((hAasg τ1 q h1).symm.trans (hAasg τ2 q h2))
      rw [← Finset.sum_biUnion hdisj]
      have hinj : Function.Injective pq := fun a b hab => congrArg Subtype.val hab
      rw [← Finset.sum_image (f := up c) (g := pq) (fun a _ b _ hab => hinj hab)]
      exact hI3p c hc _
    refine le_trans ((Fintype.sum_sum_type _).trans_le ?_)
      (le_trans (add_le_add (hI3a c hc) hApend) h1)
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine le_of_eq ?_
    rw [Finset.sum_add_distrib, ← add_assoc, QUNv.sum_asg (QUO2aRun.stepDataT P Z R' bs tr).asgA (ua c)]
    rfl
  · -- (I3) ord
    intro c hc s
    have hinj : Function.Injective pq := fun a b hab => congrArg Subtype.val hab
    exact le_trans (sum_sumElim_le (uo c) (fun q => up c (pq q.1)) s _ _ (hI3o c hc)
      (fun t => sum_le_of_inj (up c) (fun q => pq q.1) (fun a b hab => Subtype.ext (hinj hab)) t _
        (hI3p c hc))) h2
  · -- (I3) pend
    intro c hc s
    have hinj : Function.Injective pq := fun a b hab => congrArg Subtype.val hab
    exact le_trans (sum_le_of_inj (up c) (fun q => pq q.1.1)
      (fun a b hab => Subtype.ext (Subtype.ext (hinj hab))) s _ (hI3p c hc)) h3

/-! ## The clock induction and the row, with the repaired step leaf -/

section Clock
variable {L : ℕ}

/-- **`sampInv_run` with the repaired step leaf `SampStepLemmaW`** (and `0 ≤ W`, `0 ≤ ε ≤ 1`, `0 ≤ us`). -/
theorem sampInv_run' (hS : SampStepLemmaW) {T : TwoRun L} {N : ℕ} (ok : T.OK N) (W ε us Ct : ℝ)
    (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan) (har : pl.Step N)
    (e0 : LocIso (UL L) (T.rA 0).Y (T.rB 0).Y) (h0 : SampInvE W ε us Ct S φ dv (pl.σ 0) e0)
    (hpass : ∀ j (hj : j < N) (e : LocIso (UL L) (T.rA j).Y (T.rB j).Y),
      SampInvE W ε us Ct S φ dv (pl.σ j) e →
      SampInvE W ε us Ct S φ dv (pl.σP j) (passIsoN (TwoRun.ctx ok j hj e) (T.πA j) (T.πB j)))
    (hfacts : ∀ j, j < N → SStepFacts T W ε us Ct S φ j) :
    ∀ j, j ≤ N → ∃ e : LocIso (UL L) (T.rA j).Y (T.rB j).Y, SampInvE W ε us Ct S φ dv (pl.σ j) e := by
  intro j hj
  obtain ⟨e, he, -⟩ := TwoRun.run_inv ok (fun j _ _ e => SampInvE W ε us Ct S φ dv (pl.σ j) e)
    (fun j _ _ e => SampInvE W ε us Ct S φ dv (pl.σP j) e) e0 h0 hpass
    (fun j hj e1 he1 => by
      have hf := hfacts j hj
      have key : ∀ tb : Fin (T.bs j).length → unitaryGroup (Config L) ℂ, tb = T.tA j →
          SampInvE W ε us Ct S φ dv (pl.σ (j + 1))
            (stepIsoU T.hm e1 (ok.nePA j hj) (ok.nePB j hj) (T.reg j) (T.bs j) (T.tA j) tb (T.cnj j)) := by
        rintro _ rfl
        obtain ⟨h1, h2, h3⟩ := har j hj
        exact hS T.hm e1 (ok.nePA j hj) (ok.nePB j hj) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) W ε us Ct
          hW hε hε1 hus S φ dv (pl.σP j) (pl.σ (j + 1)) hf.herm hf.herm' hf.asg h1 h2 h3 he1
      exact key _ hf.rot) j hj
  exact ⟨e, he⟩

end Clock

section Pair
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **`sampInv_row` with the repaired step leaf.** -/
theorem sampInv_row' (hS : SampStepLemmaW) {cn : TabMode} {p : Bix → unitaryGroup (Config L) ℂ}
    {W ε us Ct : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    {S : Finset (coords e)} {φ : coords e → Fin L → ℝ} {x y : coords e → ℝ}
    {dv : coords e → ℝ} (h : SampIn F par' γ L e r cn p W ε us Ct S φ x y dv) :
    ∃ (σ : Sec) (E : LocIso (UL L) (runR F par' γ L e r (frzProv p) cn x (jOf F.par e)).Y
      (runR F par' γ L e r (frzProv p) cn y (jOf F.par e)).Y), SampInvE W ε us Ct S φ dv σ E := by
  obtain ⟨ok, pl, har, ⟨e0, h0⟩, hp, hf⟩ := h
  obtain ⟨E, hE⟩ := sampInv_run' hS ok W ε us Ct hW hε hε1 hus S φ dv pl har e0 h0 hp hf (jOf F.par e) le_rfl
  exact ⟨pl.σ (jOf F.par e), E, hE⟩

end Pair

end QRS4C
