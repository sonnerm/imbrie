import imbrie.QAEncoderMonomial
import imbrie.QPBXTCWeightCoreRun
import imbrie.QPT2Cover
import imbrie.QPBXMEx
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXTCLinkRun
import imbrie.QPBXEncFNest

/-! Locality of every labelled summand in the physical ledger.
The bound on the accepted shell is its actual slot set, even when
a connector's full booking extends farther. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX PX.PW PX.RP QPT2Cover
open QPBXM QPBXTC QPBXTC.CEx QPBXTCLink QPBXTCWeightCore QPBXEncFNest

namespace QAEncoder.Monomial
variable {L : ℕ}
private structure Ledger {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, Safe (Y.st.part.phys (Y.st.ord.entry i).book) (e.ord i)
  pend : ∀ q, Safe (Y.st.part.phys (Y.st.pend.entry q).base) (e.pend q)
  atom : ∀ a, Safe (Y.st.part.phys (Y.st.atom a).book) (e.atom a)

private structure Values {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry i).book) (ceval (e.ord i))
  pend : ∀ q, MFI.SupportedOn (Y.st.part.phys (Y.st.pend.entry q).base) (ceval (e.pend q))
  atom : ∀ a, MFI.SupportedOn (Y.st.part.phys (Y.st.atom a).book) (ceval (e.atom a))

section Pass
variable {Y : GState L} (P : Params) (j : ℕ) {e : CExP Y}

private theorem accepted (h : Ledger e) (hb : I1RPShell.Book Y) (a : Weak.AccIx P Y.st) :
    Safe (Y.st.part.phys (Weak.tBook Y.st a.1.1 a.1.2)) (cshellEx P j e a) :=
  (shell P j a (h.ord a.1.1)).mono (sinfo_S_sub_tBook P j hb a)

private def Residual (e : CExP Y) : Prop :=
  ∀ i ∈ Weak.sel P Y.st, MFI.SupportedOn (Y.st.part.phys (Weak.base Y.st i)) (ceval (cresEx P j e i))

private theorem no_ref {b : CEx L} (hs : IsNote b) : ∀ V, b ≠ .leaf .ref V := by
  rintro V rfl; cases hs

private theorem raw_word (h : Ledger e) (hb : I1RPShell.Book Y) (hs : Stamped e)
    (hr : Residual P j e) (w : Weak.Word P Y.st) :
    Safe (Y.st.part.phys (Weak.wBook P Y.st w)) (cwordEx P j e w) := by
  have hn (s : Weak.Seed P Y.st) : ∀ V, cseedEx P j e s ≠ .leaf .ref V := by
    obtain ⟨⟨i, κ⟩, hv⟩ := s
    cases κ
    · exact no_ref (hs.ord _)
    · intro V hV; cases hV
    · intro V hV; cases hV
    · intro V hV; cases hV
    · exact no_ref (hs.ord _)
  have seed (s : Weak.Seed P Y.st) : Safe (Y.st.part.phys (Weak.sBook P Y.st s)) (cseedEx P j e s) := by
    obtain ⟨⟨i, κ⟩, hv⟩ := s
    cases κ
    · exact h.ord i
    · exact pinch (h.ord i)
    · exact offd (h.ord i)
    · exact opaque_safe (hr i (WeakA.mem_short_sel P hv.1)) (fun _ => rfl)
    · exact (h.ord i).mono (Y.st.part.phys_mono (QUTreeWord.book_sub_base _ _))
  exact word (hn _) ((seed _).mono (Y.st.part.phys_mono subset_union_left))
    (fun k => (accepted P j h hb _).mono (phys_tBook_sub_wBook P w k))

private theorem pass (h : Ledger e) (hb : I1RPShell.Book Y) (hs : Stamped e)
    (hr : Residual P j e) (hv : Values (e.pass P j)) : Ledger (e.pass P j) where
  ord := by
    intro x
    refine note (e := cexPassOrd P j e x) (ordNote (gpassZ P Y) x) (hv.ord x) ?_
    rcases x with i | w
    · exact h.ord i.1
    · exact raw_word P j h hb hs hr w.1
  pend := by
    intro x
    refine note (e := cexPassPend P j e x) (pendNote (gpassZ P Y) x) (hv.pend x) ?_
    rcases x with ((q | i | w | w) | z)
    · exact h.pend q
    · exact opaque_safe (hr i.1 i.2) (fun _ => rfl)
    · exact raw_word P j h hb hs hr w.1
    · refine word (no_ref (hs.pend _)) ((h.pend _).mono (Y.st.part.phys_mono subset_union_left)) ?_
      exact fun k => (accepted P j h hb _).mono (phys_shell_sub_ext P w.shells _ k)
    · refine word (by intro V hV; cases hV)
        ((opaque_safe (hr z.seed z.seed_sel) (fun _ => rfl)).mono (Y.st.part.phys_mono subset_union_left)) ?_
      exact fun k => (accepted P j h hb _).mono (phys_shell_sub_ext P z.shells _ k)
  atom := by
    intro x
    refine note (e := cexPassAtom P e x) (atomNote (gpassZ P Y) x) (hv.atom x) ?_
    rcases x with a | i
    · exact h.atom a
    · exact pinch (h.ord i.1)
end Pass

private theorem start (Y : GState L) (hv : Values (CExP.start Y)) : Ledger (CExP.start Y) where
  ord i := note (ordNote Y i) (hv.ord i)
    (opaque_safe (e := .leaf .start (Y.st.ord.entry i).op) (hv.ord i) (fun _ => rfl))
  pend q := note (pendNote Y q) (hv.pend q)
    (opaque_safe (e := .leaf .start (Y.st.pend.entry q).op) (hv.pend q) (fun _ => rfl))
  atom a := note (atomNote Y a) (hv.atom a)
    (opaque_safe (e := .leaf .start (Y.st.atom a).op) (hv.atom a) (fun _ => rfl))

private theorem step {Z : GState L} {e : CExP Z} (g : GData Z) (hg : IsStrong g.toStrongData)
    (h : Ledger e) (hv : Values (e.step g)) : Ledger (e.step g) where
  ord := by
    intro x
    refine note (e := cexStepOrd e g x) (ordNote g.out x) (hv.ord x) ?_
    rcases x with i | q
    · exact rotate g hg _ (h.ord _)
    · exact rotate g hg _ (h.pend _)
  pend q := note (pendNote g.out q) (hv.pend q)
    (rotate g hg _ (h.pend _))
  atom := by
    intro x
    have hx := hv.atom x
    refine note (e := cexStepAtom e g x) (atomNote g.out x) hx ?_
    rcases x with a | t
    · exact (h.atom _).mono (Partition.phys_subset_rebook Z.st.part g.part _)
    · exact opaque_safe (e := .leaf .table (g.toStrongData.Ftab t)) hx (fun _ => rfl)

variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts} {ω : Disorder}

private theorem values (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) (L j : ℕ) : Values (texCAt F γ ω L j) := by
  have hw := (QPFacts.run_inv h hω L j).1.wf
  constructor
  · intro i
    rw [csound_ord]
    exact (hw.j2.ord i).1
  · intro q
    rw [csound_pend]
    exact (hw.j2.pend q).1
  · intro a
    rw [csound_atom]
    exact ShellA.atom_supported hw a

private theorem pass_values (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) (L j : ℕ) :
    Values ((texCAt F γ ω L j).pass (F.Pr γ ω) j) := by
  have hw := (QPCI.passZ_interWF h hω L j).j2
  have he := (sound_exAt F γ ω L j).pass (P := F.Pr γ ω)
  have hh : (((texCAt F γ ω L j).pass (F.Pr γ ω) j).toT).forget =
      (exAt F γ ω L j).pass (F.Pr γ ω) := by
    rw [toT_pass (csound_atom F γ ω L j), toT_texCAt, QPBXT.forget_pass, QPBXT.forget_texAt]
  constructor
  · intro i
    change MFI.SupportedOn _
      (Ex.eval (((((texCAt F γ ω L j).pass (F.Pr γ ω) j).toT).forget).ord i))
    rw [hh, he.ord]
    exact (hw.ord i).1
  · intro a
    change MFI.SupportedOn _
      (Ex.eval (((((texCAt F γ ω L j).pass (F.Pr γ ω) j).toT).forget).pend a))
    rw [hh, he.pend]
    exact (hw.pend a).1
  · intro a
    change MFI.SupportedOn _
      (Ex.eval (((((texCAt F γ ω L j).pass (F.Pr γ ω) j).toT).forget).atom a))
    rw [hh, he.atom]
    have hw' := (QPFacts.run_inv h hω L j).1.wf
    rcases a with b | i
    · exact ShellA.atom_supported hw' b
    · exact CrowdedRun.diagonal_supported (hw'.j2.ord i.1).1

private theorem pass_run (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) (L j : ℕ) (hl : Ledger (texCAt F γ ω L j)) :
    Ledger ((texCAt F γ ω L j).pass (F.Pr γ ω) j) := by
  have hw := (QPFacts.run_inv h hω L j).1.wf
  have hs : Stamped (texCAt F γ ω L j) := stamped_run _ _ _ _ _ _ j
  refine pass _ j hl (QPBXTCRows.book_of_wf hw) hs ?_ (pass_values h hω L j)
  intro i hi
  rw [cres_eval]
  exact WeakB.R_supp (PX.SH.withRq_valid F.bp h.valid) hw hi

private theorem run (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) (L : ℕ) : ∀ j, Ledger (texCAt F γ ω L j)
  | 0 => start _ (values h hω L 0)
  | j+1 => step _ (safeZ_isGated (L := L) (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (PX.SH.withRq_valid F.bp h.valid).a_mono (F.runAt γ ω L j).1 (F.runAt γ ω L j).2).strong
      (pass_run h hω L j (run h hω L j)) (values h hω L (j+1))

theorem ordinary (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) (j : ℕ) (i : (St F γ ω L j).ord.idx) :
    Safe ((St F γ ω L j).part.phys ((St F γ ω L j).ord.entry i).book) ((texCAt F γ ω L j).ord i) :=
  (run h hω L j).ord i

theorem pending (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) (j : ℕ) (a : (St F γ ω L j).pend.idx) :
    Safe ((St F γ ω L j).part.phys ((St F γ ω L j).pend.entry a).base) ((texCAt F γ ω L j).pend a) :=
  (run h hω L j).pend a

end QAEncoder.Monomial
