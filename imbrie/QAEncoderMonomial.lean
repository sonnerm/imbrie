import imbrie.QPBXEncFNest
import imbrie.QPBXLabInjLab
import imbrie.QPBXTermsC
import imbrie.QPBXWO

/-! The spatial support of one labelled monomial. On a labelled principal
block the kernel is constant, including every numerator of the connector
factors. This holds without summing any labels. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW QPBXW QPBXTC QPBXTC.CEx

namespace QAEncoder.Monomial
variable {L : ℕ} {B D : Finset (Fin L)}

theorem projection (S : Finset (Fin L)) (z : Config L) : MFI.SupportedOn S (proj S z) :=
  fun j hj Q => QPBXBlk.commute_of_supp S {j} z _ (disjoint_singleton_right.mpr hj)
    (IntervalAverage.supportedOn_siteOp (mem_singleton_self j) Q)

theorem block {V : Op L} (h : MFI.SupportedOn B V) (z z' : Config L) :
    MFI.SupportedOn B (cmp B z z' V) :=
  IntervalAverage.SupportedOn.mul' (IntervalAverage.SupportedOn.mul' (projection _ z) h)
    (projection _ z')

theorem empty (V : Op L) (z z' : Config L) : cmp ∅ z z' V = V := by
  simp only [QPBXW.cmp, QPBXBlk.proj_empty, one_mul, mul_one]

theorem shell_value (c : ℝ) (κ : Config L → Config L → ℝ) (z z' : Config L)
    {V : Op L} (hv : MFI.SupportedOn B V)
    (hk : ∀ u v, Agree B z u → Agree B z' v → κ u v = κ z z') :
    MFI.SupportedOn B (QPBXMono.shellHom c κ (cmp B z z' V)) := by
  let X := cmp B z z' V
  have e : (Matrix.of fun u v => (κ u v : ℂ) * X u v) = ((κ z z' : ℝ) : ℂ) • X := by
    ext u v
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, X]
    rw [QPBXBlk.cmp_apply]
    by_cases h1 : Agree B z u
    · by_cases h2 : Agree B z' v
      · simp [hk u v h1 h2]
      · simp [h2]
    · simp [h1]
  change MFI.SupportedOn B ((c : ℂ) •
    PX.antisym (Matrix.of fun u v => (κ u v : ℂ) * X u v))
  rw [e]
  exact WeakB.supp_smul _ (antisym_supp (WeakB.supp_smul _ (block hv z z')))

theorem physical_kernel (p : Params) (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx)
    (cs : Fin t.conns.length → Op L)
    (z z' u v : Config L) (hu : Agree (wd X i (QLWin.dl t) (QLWin.dr t)) z u)
    (hv : Agree (wd X i (QLWin.dl t) (QLWin.dr t)) z' v) :
    let κ := kz p X i t * ∏ k, numF (numD X i t k) (cs k)
    κ u v = κ z z' := by
  simp only [Pi.mul_apply, Finset.prod_apply, numF]
  refine congrArg₂ (· * ·) (QPBXTCStruct.kz_const X i p t _ _ _ _ (fun s hs => ⟨hu s hs,hv s hs⟩)) ?_
  refine Finset.prod_congr rfl fun k _ => QPBXTCStruct.numV_congr _ _ _ _ _ _ fun d hd => ?_
  obtain ⟨a, l, r, hl, hr, he⟩ := QPBXTCStruct.numD_spec X i t k d hd
  rw [he]
  exact ⟨QPBXTCStruct.zeta_const X i a l r z u (fun s hs => (hu s (QPBXR1.winS_mono _ _ hl hr hs)).symm),
    QPBXTCStruct.zeta_const X i a l r z' v (fun s hs => (hv s (QPBXR1.winS_mono _ _ hl hr hs)).symm)⟩

theorem fold_support (l : List (Op L)) (hl : ∀ X ∈ l, MFI.SupportedOn B X)
    {V : Op L} (hv : MFI.SupportedOn B V) :
    MFI.SupportedOn B (l.foldl (fun Y X => PX.comm X Y) V) := by
  induction l generalizing V with
  | nil => exact hv
  | cons X l ih =>
    refine ih (fun Y hy => hl Y (List.mem_cons_of_mem _ hy)) ?_
    exact fun j hj Q => WeakB.commute_comm (hl X List.mem_cons_self j hj Q) (hv j hj Q)

def Safe (B : Finset (Fin L)) (e : CEx L) : Prop :=
  ∀ cut a, a ∈ labelingsC (stdPlanC cut) e → MFI.SupportedOn B a.lEvalC

theorem Safe.mono {e : CEx L} (h : Safe B e) (hs : B ⊆ D) : Safe D e :=
  fun cut a ha => (h cut a ha).mono hs

theorem opaque_safe {e : CEx L} (h : MFI.SupportedOn B (ceval e))
    (ht : ∀ cut, labelingsC (stdPlanC cut) e = [.opq e]) : Safe B e := by
  intro cut τ hτ
  rw [ht, List.mem_singleton] at hτ
  subst τ
  exact h

theorem note {e : CEx L} (m : QPBXM.Note L)
    (hs : MFI.SupportedOn B (ceval (.note m e))) (he : Safe B e) : Safe B (.note m e) := by
  intro cut τ hτ
  rw [labelingsC] at hτ
  split at hτ
  · obtain rfl := List.mem_singleton.mp hτ
    exact hs
  · obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
    simpa only [CLEx.lEvalC, stdPlanC, empty, QPBXT.UKind.op] using he cut a ha

theorem pinch {e : CEx L} (h : Safe B e) : Safe B (.pinch e) := by
  intro cut τ hτ
  obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
  simp only [CLEx.lEvalC, stdPlanC, empty, QPBXT.UKind.op]
  exact CrowdedRun.diagonal_supported (h cut a ha)

theorem offd {e : CEx L} (h : Safe B e) : Safe B (.offd e) := by
  intro cut τ hτ
  obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
  simp only [CLEx.lEvalC, stdPlanC, empty, QPBXT.UKind.op]
  exact (h cut a ha).sub (CrowdedRun.diagonal_supported (h cut a ha))

theorem rotate {Z : GState L} (g : GData Z) (hg : IsStrong g.toStrongData)
    (K : Finset (Fin Z.st.part.n)) {e : CEx L} (h : Safe (Z.st.part.phys K) e) :
    Safe (g.part.phys (Z.st.part.rebook g.part K)) (.conj g.Tall e) := by
  intro cut τ hτ
  obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
  simp only [CLEx.lEvalC, stdPlanC, empty, QPBXT.UKind.op]
  exact g.toStrongData.conj_supp hg K (h cut a ha)

theorem word {c : ℝ} {e : CEx L} {n : ℕ} {sh : Fin n → CEx L}
    (hno : ∀ V, e ≠ .leaf .ref V) (he : Safe B e) (hc : ∀ i, Safe B (sh i)) :
    Safe B (.word c e n sh) := by
  intro cut τ hτ
  obtain ⟨_, a, _, _, as, _, ha, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
  have hk (k : ℕ) : (stdPlanC cut).kidSites (.word c e n sh) k = ∅ := by
    cases e with
    | leaf l V => cases l <;> first | rfl | exact (hno _ rfl).elim
    | _ => rfl
  simp only [CLEx.lEvalC, hk, empty]
  refine WeakB.supp_smul _ (fold_support _ ?_ (he cut a ha))
  intro X hX
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hX
  exact hc i cut _ (has i)

theorem shell {Y : GState L} (p : Params) (j : ℕ) {e : CExP Y} (a : Weak.AccIx p Y.st)
    (h : Safe (Y.st.part.phys (Y.st.ord.entry a.1.1).book) (e.ord a.1.1)) :
    Safe (QPBXT.sinfo p j Y a.1.1 a.1.2).S (cshellEx p j e a) := by
  intro cut τ hτ
  obtain ⟨_, b, _, _, bs, _, hb, _, _, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
  refine shell_value _ _ _ _ (((offd h) cut b hb).mono (QPBXEncFNest.phys_sub_winS _ _ _ _)) ?_
  exact physical_kernel p Y.st a.1.1 a.1.2 _ _ _

end QAEncoder.Monomial
