import imbrie.QAEncoderFeePass
import imbrie.QAEncoderFeeTop

/-! # The actual fixed part of the off-rotation charge

The full labelled connector-jump and opaque-item cost, on every
physical witness, is at most 14645 times the root grade. Neither a
separation hypothesis for repeated jumps nor an overlap estimate
on a hand-chosen family of intervals is needed.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RP

namespace QAEncoder.Fees
variable {L j : ℕ} {d : Model L} {Crec : QRPC.ConstRec} {P : DisorderLaw}
variable {q : QXFinal3.Par} {γ : ℝ} {ω : Disorder}
local notation "F" => QXFinal3.F3g Crec P q
local notation "A" => QPRun.RuleFam.Pr F γ ω
local notation "X" r => QPT2Cover.St F γ ω L r

theorem run (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω)
    (hx : d.f.X = X j) (hn : d.f.N = QPBXEncF.newCells F γ ω L) (hj : j = d.f.j) :
    ∀ k ≤ j, Ledger d k ((A).a (k+1)) (QUBxTree.runTrees F γ ω L k) (QPBXTC.texCAt F γ ω L k)
  | 0, _ => by
    constructor
    · intro i; exact Budget.stamp (Budget.blank rfl)
    · intro i; exact Budget.tag (Budget.blank rfl) (fun _ hr => hr.down)
    · intro i; exact Budget.stamp (Budget.blank rfl)
  | k+1, hk => by
    have h := QXFinal.legal_X P.densityBound hγ
    have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
    have h₁ := run hγ hω hx hn hj k (Nat.le_of_succ_le hk)
    have hs := Stage.physical hγ hω hx (Nat.le_of_succ_le hk)
    have h₂ := h₁.pass hs (by
      change (A).a (k+1) ≤ (A).b (X k).k
      rw [QPKeys.clock]
      exact (hp.a_mono (Nat.lt_succ_self _)).le)
    have h₃ := Budget.step h₂
      (safeZ_isGated (L := L) (A) (F).par ((F).D L) ((F).gate γ ω L) hp.a_mono
        ((F).runAt γ ω L k).1 ((F).runAt γ ω L k).2)
      (show k < d.f.j by omega)
      (by rw [hn]; exact QPBXEncFNest.ndS_Tall_run F γ ω L k)
      (by rw [hn]; exact new_run F γ ω L k)
    have he : (A).b (X k).k = (A).a (k+1+1) := by rw [QPKeys.clock]; rfl
    rw [← he]
    exact h₃

theorem outer {d : Model L} (j : ℕ) (b : QPBXT.TEx L) :
    Contribute d j (.tex b) 0 := by
  intro a ha p ht _ _ hb
  obtain rfl := List.mem_singleton.mp ha
  refine ⟨⟨hb,?_⟩,opaque_cert _ _ _ _ _⟩
  simp only [Launch.jumpHull,Launch.shadow _ _ ht,QPBXTC.CLEx.toL,QPBXEncF.usubF,QREBGuide.hullI,
    Finset.inter_empty,Finset.not_nonempty_empty,↓reduceDIte,Finset.card_empty,Nat.zero_le]

theorem root_due {Y : GState L} {E : QPBXTC.CExP Y} {T : QUBxTree.Trees Y} {P : Params}
    {m : ℕ} (h : Ledger d j m T E) (hs : Stage d P j m T E)
    (V : QPBXT.TExP Y) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx)
    (he : d.root = T.ord i) (ht : QPBXTC.TL d.root d.cut d.cls [] (E.ord i)) :
    Payroll d.f d.cut j (QPBXTC.rootC P j E V 1 i t) (T.ord i).mass := by
  have h₁ := (h.ord i [] (by rw [QUY1Tree.sub,he]) ht).offd
  have h₂ := (hs.ord i).offd.normal h₁
  have h₃ : Payroll d.f d.cut j (QPBXTC.rootC P j E V 1 i t)
      ((T.ord i).mass + ∑ _ : Fin t.conns.length, 0) :=
    shell_payroll (M := fun _ => 0) h₂ rfl (fun _ => outer (d := d) j _)
  simpa only [Finset.sum_const_zero,add_zero] using h₃

theorem fixed [QRPC.Adm Crec] (hγ : (F).InRange γ) {i : (X j).ord.idx}
    {t : ShellIx (X j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t))
      (QPBXTC.texShellAtC F γ ω L j i t))
    (cells : QPCodex.CellRule.Cells L) {u v : Config L} {g : QPBXEncF.Gd}
    (h : Thread.Witness τ false ∅ g u v) :
    Trace.fixedWindow cells (QPBXEncF.usubF τ.toL) g τ.toL [] ≤
      14645 * QPT2Cover.grade F γ ω L j i := by
  let d : Model L := ⟨⟨τ,X j,QPBXEncF.newCells F γ ω L,j,cells,g⟩,
    QPBXTCLink.cutYO F γ (2/3) L ω j i t,QPBXY.rootT F γ L ω j i,QPBXY.StopAt F γ (2/3) L ω j i⟩
  have hl := run (d := d) hγ hf.1 (j := j) rfl rfl rfl j le_rfl
  have hs := Stage.physical (d := d) hγ hf.1 (j := j) rfl (le_refl j)
  have ht := QPBXTCCresFin.treeLink_F3Og hγ L ω j i t hf
  have hm := root_due hl hs (QPBXT.texAt F γ ω L j) i t rfl ht
  rw [(QUBxTreeRun.good_runTrees (QXFinal.legal_X P.densityBound hγ) hf.1 L j).mord i] at hm
  obtain ⟨D,B,hp,_,hc⟩ := hm τ hτ [] (Launch.atC_nil _) (Thread.physical_slots hτ) (Age.root _ _)
  have h₁ := fixed_certificate hγ hf hτ cells h (m := 1400 * QPT2Cover.grade F γ ω L j i)
    ⟨D,hp,(Nat.le_add_right _ _).trans hc⟩
  omega

end QAEncoder.Fees
