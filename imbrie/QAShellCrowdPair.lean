import imbrie.QAShellCrowdSide
import imbrie.QAShellScale
import imbrie.QAEncoderReindex

/-! # The absolute difference of two crowded shells -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX PX.PW

namespace QAShell

variable {L : ℕ} {Y Z : GState L} {P P' : Params}
  (C : QUNv.PCtx P P' Y Z)

theorem reindex_id {ι : Type} (t : ShellIx ι) : reindex id t = t := by cases t <;> rfl

theorem crowd_pair (h : Tiny P.ε) (hP : P.Valid) (haux : P.δaux = QPConstEx.δT)
    (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) (hn : 1 ≤ (Y.st.ord.entry a.1.1).grade)
    (hq : (Weak.reset P Y.st a.1.1:ℝ) ≤ 39/40 * (Y.st.ord.entry a.1.1).grade)
    (cs : I1WPrim.Units L) (hd : cs.Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hg : ∀ c ∈ cs, 0 ≤ c.2 ∧ c.2 ≤ 1)
    (cs' : I1WPrim.Units L) (hd' : cs'.Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hg' : ∀ c ∈ cs', 0 ≤ c.2 ∧ c.2 ≤ 1)
    (hχ : P.χ = Birth.Stage.Cutoff.witness) (hχ' : P'.χ = P.χ) {R D : ℝ}
    (hw : Width (Weak.win P Y.st a.1.1) (Weak.win P' Z.st (QUNear.eoU C.e a.1.1)) R D)
    (hR : ∀ k : ℕ, k ≤ 3 → R^k ≤ P.ε ^ (-((Y.st.ord.entry a.1.1).grade:ℝ)/20000))
    (ho : let g := Y.st.ord.entry a.1.1
      ‖g.op‖ ≤ rate P.ε g.weight g.grade * partner P.ε g.grade)
    (ho' : let g := Y.st.ord.entry a.1.1
      ‖(Z.st.ord.entry (QUNear.eoU C.e a.1.1)).op‖ ≤ rate P.ε g.weight g.grade * partner P.ε g.grade)
    (ha : ∀ k ∈ a.1.2.conns, ‖(Y.st.atom k).op‖ ≤
      QAGauge.bracket Y.st (P.ε ^ (157:ℝ)) k * partner P.ε (Y.st.ord.entry a.1.1).grade)
    (ha' : ∀ k ∈ a.1.2.conns, ‖(Z.st.atom (QUNear.eaU C.e k)).op‖ ≤
      QAGauge.bracket Y.st (P.ε ^ (157:ℝ)) k * partner P.ε (Y.st.ord.entry a.1.1).grade) :
    ‖I1WPrim.shellS P' cs' Z.st (QUNv.eAccU C a).1.1 (QUNv.eAccU C a).1.2 - I1WPrim.shellS P cs Y.st a.1.1 a.1.2‖ ≤
      rate P.ε (QULocNF.twN P Y.st (QUNv.lF P Y) a) (QULocNF.tgN P Y.st (QUNv.lF P Y) a) / 1024 := by
  have h1 := crowd_side (i := a.1.1) (t := a.1.2) h hP haux hn hq cs hd hg hχ
    hw.left hw.lo hR id ho ha
  have h2 := crowd_side (i := a.1.1) (t := a.1.2) h hP haux hn hq cs' hd' hg'
    (hχ'.trans hχ) hw.right hw.hi hR (QUNear.eaU C.e) ho' ha'
  rw [reindex_id] at h1
  rw [QUNv.eAccU_fst, eAccU_second]
  refine (norm_sub_le _ _).trans ((add_le_add h2 h1).trans_eq ?_)
  change _ = rate P.ε (Weak.tWeight P Y.st a.1.1 a.1.2)
    (Weak.tGrade P Y.st a.1.1 a.1.2) / 1024
  ring

end QAShell
