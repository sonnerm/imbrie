import imbrie.QFClsNES
import imbrie.QPBXTCStopRule
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsTag
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QRM7W8b
import imbrie.QRM7W8d
import imbrie.QRM7W9G
import imbrie.QRM7W9R
import imbrie.QRM7W9S
import imbrie.QXFinal3

/-! # QFClsRA · `RootActInStmt` at F3g (every cut)

QA workflow, lead `cls`, round 2, worker `cls-r2-ra`. Log: `QF_CLS_cls-r2-ra.md`. New file; nothing edited.

Paper: a surviving term `τ` of the capped shell is `CLEx.shell σ0 1 κ σ0.S z0 z0' a0 …` with
`a0 ∈ labelingsC (stdPlanC cut) (.offd (e.ord i))`. By the labeled J2 (`lj2Run_of_legal`), `lEvalC a0` is
supported on `phys(book i)`. `lEvalC τ ≠ 0` forces `cmp σ0.S z0 z0' (lEvalC a0) ≠ 0`, which gives `u`, `v` agreeing
with `z0`, `z0'` on `σ0.S` and a nonzero entry; entries vanish when `u s ≠ v s` off the support, so
`z0 s = z0' s` on `σ0.S \ phys(book i)`. Hence root-active sites lie in `phys(book i)`, whose cells are the root
cells (`rootCells_eq_book`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cover QPBXT QPBXTC QPBXTCStop QXFinal3

namespace QFClsRA

open CLEx QRM7

section Gen
variable {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

/-- The support step: a nonzero block of a supported operator has equal labels off the support. -/
theorem labels_agree_off {L : ℕ} {S W : Finset (Fin L)} {z z' : Config L} {X : Op L}
    (hX : MFI.SupportedOn W X) (hne : QPBXW.cmp S z z' X ≠ 0) {s : Fin L} (hsS : s ∈ S) (hsW : s ∉ W) : z s = z' s := by
  obtain ⟨u, v, hu, hv, huv⟩ := w8_cmp_ne hne
  by_contra hs
  apply huv
  apply QPBXCarry.entry_eq_zero hX s hsW u v
  rw [hu s hsS, hv s hsS]
  exact hs

theorem rootAct_sub {L : ℕ} {S0 W : Finset (Fin L)} {z0 z0' : Config L} {a0 : CLEx L}
    (hsupp : MFI.SupportedOn W (lEvalC a0)) (hne : QPBXW.cmp S0 z0 z0' (lEvalC a0) ≠ 0) :
    ∀ x ∈ S0, z0 x ≠ z0' x → x ∈ W := by
  intro x hx hz
  by_contra hxW
  exact hz (labels_agree_off hsupp hne hx hxW)

theorem rootActIn_of_legal (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (cut : CutFam F γ) :
    QFClsNES.RootActInStmt F γ cut := by
  intro L ω j i t hf τ hτ hne
  have hω : AJGood.UnitBox ω := hf.1
  have hL := (lj2Run_of_legal h L ω hω j).ord i
  unfold ltYCx texShellAtC rootC at hτ
  simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
  obtain ⟨w0, hw0, a0, ha0, f, hf', rfl⟩ := hτ
  have hS0 : (stdPlanC (cut L ω j i t)).kidSites
      (CEx.shell (sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t) 1 (kz (F.Pr γ ω) (F.runAt γ ω L j).1.st i t)
        ((texCAt F γ ω L j).ord i).offd t.conns.length (numD (F.runAt γ ω L j).1.st i t)
        fun k => CEx.tex ((texAt F γ ω L j).atom (t.conns.get k))) 0 =
      (sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t).S := rfl
  rw [hS0] at hw0 hne ⊢
  have ha0' : a0 ∈ labelingsC (stdPlanC (cut L ω j i t)) (.offd ((texCAt F γ ω L j).ord i)) := by
    simp only [labelingsC, List.mem_flatMap, List.mem_map]; exact ha0
  have hsupp := (hL.offd) (cut L ω j i t) a0 ha0'
  have hP : QPBXW.cmp (sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t).S w0.1 w0.2 (lEvalC a0) ≠ 0 := by
    intro h0
    apply hne
    simp only [lEvalC]
    rw [h0, map_zero]
  intro p hp
  simp only [rootActP] at hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  have hx' : ∃ a : Fin L, (a ∈ (sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t).S ∧ w0.1 a ≠ w0.2 a) ∧
      (a : ℕ) = x := by
    simpa using hx
  obtain ⟨a, ⟨hxS, hxne⟩, rfl⟩ := hx'
  have hxW := rootAct_sub hsupp hP a hxS hxne
  unfold projRoot
  rw [rootCells_eq_book h hω L j i]
  refine Finset.mem_image.2 ⟨QUY1Tree.rootCell (St F γ ω L j) (a : ℕ),
    Finset.mem_image.2 ⟨(St F γ ω L j).part.cellOf a, (PX.Partition.mem_phys _).1 hxW, ?_⟩, rfl⟩
  simp [QUY1Tree.rootCell, a.isLt]

end Gen

/-- **`RootActInStmt` at F3g, every cut** (statement verbatim from `QFClsNES`). -/
theorem rootActIn_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ) :
    QFClsNES.RootActInStmt (F3g Crec P q) γ cut :=
  rootActIn_of_legal (QUDRFin.legal_F3g P q hγ) cut

end QFClsRA
