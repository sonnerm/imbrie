import imbrie.QUNvRun
import imbrie.QULocNF

/-! # Positivity of the nominal weights for arbitrary providers

The sign is a syntactic invariant even with exterior data of arbitrary
magnitude. In particular every cap in a paired pass has nonnegative radius.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QUNv QULocNF

namespace QAGauge

variable {L : ℕ} {Y : GState L} {P : Params}

structure NonnegWeights (Y : GState L) : Prop where
  atom : ∀ a, 0 ≤ (Y.st.atom a).weight
  ord : ∀ i, 0 ≤ (Y.st.ord.entry i).weight
  pend : ∀ q, 0 ≤ (Y.st.pend.entry q).weight

theorem NonnegWeights.start (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool)
    (ω : Disorder) (o : ℤ) (plus : Config L) :
    NonnegWeights (FC.fstartY P n μ ω o L plus) := by
  constructor
  · rintro (b|i)
    · exact zero_le_one
    · exact (Rat.cast_pos.mpr (I1YInvA.posRTY_pos P o L μ i)).le
  · intro i
    exact (Rat.cast_pos.mpr (I1YInvA.ordRTY_pos P o L μ i)).le
  · intro q
    exact (Rat.cast_pos.mpr (I1YInvA.pendRTY_pos P o L μ q)).le

theorem NonnegWeights.shell (h : NonnegWeights Y) (hP : P.Valid)
    (a : AccN P Y.st (lF P Y)) : 0 ≤ twN P Y.st (lF P Y) a := by
  refine mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hP.Ksh)
    (pow_nonneg hP.δaux_pos.le _)) (h.ord a.1.1)) ?_
  exact List.prod_nonneg (by
    intro r hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.1 hr
    exact h.atom j)

theorem NonnegWeights.residual (h : NonnegWeights Y) (hP : P.Valid)
    (i : Y.st.ord.idx) : 0 ≤ RwN P Y.st (lF P Y) i := by
  unfold RwN
  split
  · exact h.ord i
  · exact mul_nonneg (mul_nonneg (le_trans (by norm_num) hP.Cres) (by positivity)) (h.ord i)

theorem NonnegWeights.seed (h : NonnegWeights Y)
    (s : OSeedN P Y.st (lF P Y)) : 0 ≤ oswN P Y.st (lF P Y) s := by
  unfold oswN
  split
  · exact mul_nonneg (by norm_num) (h.ord _)
  · exact h.ord _

theorem NonnegWeights.word (h : NonnegWeights Y) (hP : P.Valid)
    {B : Type} {K : B → Finset (Fin Y.st.part.n)}
    (w : I1QWord.WordT B (AccN P Y.st (lF P Y)) K (tbN P Y.st (lF P Y)))
    (sw : B → ℝ) (hs : ∀ b, 0 ≤ sw b) :
    0 ≤ I1QWord.WordT.weight sw (twN P Y.st (lF P Y)) w :=
  mul_nonneg (mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _)) (hs _))
    (Finset.prod_nonneg fun _ _ => h.shell hP _)

theorem NonnegWeights.pass (h : NonnegWeights Y) (hP : P.Valid) (π : I1WPass.Prim Y.st) :
    NonnegWeights (FC.cpassC P Y π (lF P Y)) := by
  constructor
  · rintro (a|i)
    · exact h.atom a
    · exact h.ord i.1
  · intro i
    rw [weight_ordE]
    generalize ordE P Y (lF P Y) π i = n
    rcases n with i|w
    · exact h.ord i.1
    · exact h.word hP w (oswN P Y.st (lF P Y)) (fun s => h.seed s)
  · intro q
    rw [weight_pendE]
    generalize pendE P Y (lF P Y) π q = n
    rcases n with ((q|i|w)|v)
    · exact h.pend q
    · exact h.residual hP i.1
    · exact h.word hP w (fun q => (Y.st.pend.entry q).weight) h.pend
    · exact h.word hP v (fun i => RwN P Y.st (lF P Y) i.1) (fun i => h.residual hP i.1)

theorem NonnegWeights.step (h : NonnegWeights Y) (g : GData Y) (cn : g.tIdx → Bool) :
    NonnegWeights (QUO2aRun.outR g cn) := by
  constructor
  · rintro (i|τ)
    · exact h.atom i.1
    · change 0 ≤ (QUO2aRun.outAtom g cn (.inr τ)).weight
      rw [QUO2aRun.outAtom]
      cases cn τ <;> exact zero_le_one
  · rintro (i|q)
    · exact h.ord i
    · exact h.pend q.1
  · intro q
    exact h.pend q.1

theorem NonnegWeights.run {T : TwoRun L} (h : NonnegWeights T.Y0) (hP : T.W.P.Valid)
    (j : ℕ) : NonnegWeights (T.rA j).Y := by
  induction j with
  | zero => exact ⟨h.atom,h.ord,h.pend⟩
  | succ j ih =>
    exact (ih.pass hP (T.πA j)).step
      (QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)) (T.cnj j)

end QAGauge
