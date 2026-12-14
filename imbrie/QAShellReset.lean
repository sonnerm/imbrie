import imbrie.QAShellEnergy
import imbrie.QAShellOperator

/-! # Single reset comparison on the actual state operators -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX PX.PW

namespace QAShell

variable {L : ℕ} {Y Z : GState L} (e : I1RLDefs.LocIso (QUNear.UL L) Y Z)

def seed (i : Y.st.ord.idx) : Charge :=
  ⟨2 * ‖(Y.st.ord.entry i).op‖,2 * ‖(Z.st.ord.entry (QUNear.eoU e i)).op - (Y.st.ord.entry i).op‖⟩

def atom (j : Y.st.aIdx) : Charge :=
  ⟨max ‖(Y.st.atom j).op‖ ‖(Z.st.atom (QUNear.eaU e j)).op‖,
    ‖(Z.st.atom (QUNear.eaU e j)).op - (Y.st.atom j).op‖⟩

theorem seed_bound (i : Y.st.ord.idx) :
    Num (seed e i) (Weak.goff Y.st i) (Weak.goff Z.st (QUNear.eoU e i)) := by
  refine ⟨NormR.norm_goff_le _,?_⟩
  let X := (Z.st.ord.entry (QUNear.eoU e i)).op
  let A := (Y.st.ord.entry i).op
  change ‖(X - pinch X) - (A - pinch A)‖ ≤ 2 * ‖X - A‖
  have hm : pinch X - pinch A = pinch (X - A) := by
    ext u v
    by_cases h : u = v <;> simp [pinch,h]
  rw [sub_sub_sub_comm,hm]
  exact (norm_sub_le _ _).trans (by linarith [NormR.norm_pinch_le (X-A)])

def cost (P : Params) (R D : ℝ) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) : ℝ :=
  price P.χ R D (variation e i) (mass Y i) (stack (atom e) (seed e i) t.conns)

theorem reset {P P' : Params} (hχ : P'.χ = P.χ) (hp : Z.st.part = Y.st.part)
    (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx)
    {R D : ℝ} (hw : Width (Weak.win P Y.st i) (Weak.win P' Z.st (QUNear.eoU e i)) R D)
    (hs : MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry i).book) (Y.st.ord.entry i).op)
    (hs' : MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry (QUNear.eoU e i)).book)
      (Z.st.ord.entry (QUNear.eoU e i)).op) (z : Config L) :
    ‖Weak.A P' {Z.st with plus := z} (QUNear.eoU e i) (reindex (QUNear.eaU e) t) -
      Weak.A P {Y.st with plus := z} i t‖ ≤ cost e P R D i t := by
  rw [← PZ.Ad_eq_A P' {Z.st with plus := z} (QUNear.eoU e i) _ hw.right.ne',
    ← PZ.Ad_eq_A P {Y.st with plus := z} i _ hw.left.ne',hχ]
  have hm : 0 ≤ variation e i := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hu : 0 ≤ mass Y i := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine operator P.χ hw hm hu (reads_local {Y.st with plus := z} i hs)
    (reads_local {Z.st with plus := z} (QUNear.eoU e i) hs') (local_pair e hp i z)
    (QUNear.eaU e) t (atom e) ?_ (seed_bound e i)
  intro j _
  exact ⟨le_max_left _ _,le_max_right _ _,norm_nonneg _,val_move e hp i j z⟩
end QAShell
