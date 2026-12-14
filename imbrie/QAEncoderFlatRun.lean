import imbrie.QAEncoderFlatTurn
import imbrie.QAEncoderFlatJoin
import imbrie.QPT2Cover
import imbrie.QPBXMEx
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXTCLinkRun

/-! # The booking invariant through the physical run

Use one fixed terminal partition throughout the induction. During a
pass the partition does not change. At the step itself, the projection
into the terminal partition is unchanged by rebooking.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX PX.PW PX.RP QPT2Cover QPBXM QPBXTC QPBXTCLink

namespace QAEncoder.Flat
variable {L : ℕ} {X : State L}

private structure Ledger (X : State L) {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, Safe X (Y.st.part.phys (Y.st.ord.entry i).book) (e.ord i)
  pend : ∀ q, Safe X (Y.st.part.phys (Y.st.pend.entry q).base) (e.pend q)
  atom : ∀ a, Safe X (Y.st.part.phys (Y.st.atom a).book) (e.atom a)

private structure Values {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry i).book) (e.ord i).ceval
  pend : ∀ q, MFI.SupportedOn (Y.st.part.phys (Y.st.pend.entry q).base) (e.pend q).ceval
  atom : ∀ a, MFI.SupportedOn (Y.st.part.phys (Y.st.atom a).book) (e.atom a).ceval

section Pass
variable {Y : GState L} (P : Params) (j : ℕ) {e : CExP Y}

private theorem shell (h : Ledger X e) (hb : I1RPShell.Book Y) (a : Weak.AccIx P Y.st) :
    Safe X (Y.st.part.phys (Weak.tBook Y.st a.1.1 a.1.2)) (cshellEx P j e a) := by
  obtain ⟨x,_⟩ := Y.st.part.phys_nonempty (hb.ord a.1.1).1
  refine window (QPBXEncFNest.sinfo_S_sub_tBook P j hb a)
    (QPBXBitsGeo.img_nonempty (QPBXW3.winS_nonempty _ _ _ _ x))
    ((Monomial.shell P j a (h.ord _).supported).mono (QPBXEncFNest.sinfo_S_sub_tBook P j hb a))
    (offd ?_) (fun k => ?_)
  · exact (h.ord _).mono (Y.st.part.phys_mono (QUTreeWord.book_sub_tBook _ _ _))
  · exact (h.atom _).mono (Y.st.part.phys_mono (QUTreeWord.conn_sub_tBook _ _ _ (List.get_mem _ _)))

private def Residual (e : CExP Y) : Prop :=
  ∀ i ∈ Weak.sel P Y.st, MFI.SupportedOn (Y.st.part.phys (Weak.base Y.st i)) (cresEx P j e i).ceval

private theorem no_ref {b : CEx L} (hs : IsNote b) : ∀ V, b ≠ .leaf .ref V := by
  rintro V rfl; cases hs

private theorem raw_word (h : Ledger X e) (hb : I1RPShell.Book Y) (hs : Stamped e)
    (hr : Residual P j e) (w : Weak.Word P Y.st) :
    Safe X (Y.st.part.phys (Weak.wBook P Y.st w)) (cwordEx P j e w) := by
  have hn (s : Weak.Seed P Y.st) : ∀ V, cseedEx P j e s ≠ .leaf .ref V := by
    obtain ⟨⟨i, κ⟩, hv⟩ := s
    cases κ
    · exact no_ref (hs.ord _)
    · intro V hV; cases hV
    · intro V hV; cases hV
    · intro V hV; cases hV
    · exact no_ref (hs.ord _)
  have seed (s : Weak.Seed P Y.st) : Safe X (Y.st.part.phys (Weak.sBook P Y.st s)) (cseedEx P j e s) := by
    obtain ⟨⟨i, κ⟩, hv⟩ := s
    cases κ
    · exact h.ord i
    · exact pinch (h.ord i)
    · exact offd (h.ord i)
    · exact opaque_safe (hr i (WeakA.mem_short_sel P hv.1)) (fun _ => rfl)
    · exact (h.ord i).mono (Y.st.part.phys_mono (QUTreeWord.book_sub_base _ _))
  exact word (hn _) ((seed _).mono (Y.st.part.phys_mono subset_union_left))
    (fun k => (shell P j h hb _).mono (QPBXEncFNest.phys_tBook_sub_wBook P w k))

private theorem raw_ord (h : Ledger X e) (hb : I1RPShell.Book Y) (hs : Stamped e)
    (hr : Residual P j e) (x : (gpassZ P Y).st.ord.idx) :
    Safe X ((gpassZ P Y).st.part.phys ((gpassZ P Y).st.ord.entry x).book) (cexPassOrd P j e x) := by
  rcases x with i | w
  · exact h.ord i.1
  · exact raw_word P j h hb hs hr w.1

private theorem raw_pend (h : Ledger X e) (hb : I1RPShell.Book Y) (hs : Stamped e)
    (hr : Residual P j e) (x : (gpassZ P Y).st.pend.idx) :
    Safe X ((gpassZ P Y).st.part.phys ((gpassZ P Y).st.pend.entry x).base) (cexPassPend P j e x) := by
  rcases x with ((q | i | w | w) | z)
  · exact h.pend q
  · exact opaque_safe (hr i.1 i.2) (fun _ => rfl)
  · exact raw_word P j h hb hs hr w.1
  · refine word (no_ref (hs.pend _)) ((h.pend _).mono (Y.st.part.phys_mono subset_union_left)) ?_
    exact fun k => (shell P j h hb _).mono (QPBXEncFNest.phys_shell_sub_ext P w.shells _ k)
  · refine word (by intro V hV; cases hV)
      ((opaque_safe (hr z.seed z.seed_sel) (fun _ => rfl)).mono (Y.st.part.phys_mono subset_union_left)) ?_
    exact fun k => (shell P j h hb _).mono (QPBXEncFNest.phys_shell_sub_ext P z.shells _ k)

private theorem pass (h : Ledger X e) (hb : I1RPShell.Book Y) (hs : Stamped e)
    (hr : Residual P j e) (hv : Values (e.pass P j)) : Ledger X (e.pass P j) where
  ord := by
    intro x
    refine note (e := cexPassOrd P j e x) (ordNote (gpassZ P Y) x) (hv.ord x) ?_
    exact raw_ord P j h hb hs hr x
  pend := by
    intro x
    refine note (e := cexPassPend P j e x) (pendNote (gpassZ P Y) x) (hv.pend x) ?_
    exact raw_pend P j h hb hs hr x
  atom := by
    intro x
    refine note (e := cexPassAtom P e x) (atomNote (gpassZ P Y) x) (hv.atom x) ?_
    rcases x with a | i
    · exact h.atom a
    · exact pinch (h.ord i.1)
end Pass

private theorem initial_ledger (Y : GState L) (hv : Values (CExP.start Y)) : Ledger X (CExP.start Y) where
  ord i := note (ordNote Y i) (hv.ord i)
    (opaque_safe (e := .leaf .start (Y.st.ord.entry i).op) (hv.ord i) (fun _ => rfl))
  pend q := note (pendNote Y q) (hv.pend q)
    (opaque_safe (e := .leaf .start (Y.st.pend.entry q).op) (hv.pend q) (fun _ => rfl))
  atom a := note (atomNote Y a) (hv.atom a)
    (opaque_safe (e := .leaf .start (Y.st.atom a).op) (hv.atom a) (fun _ => rfl))

private theorem step {Z : GState L} {e : CExP Z} (g : GData Z) (hg : IsStrong g.toStrongData)
    (hr : g.part.Refines X.part) (hp : View.Ledger X e) (h : Ledger X e)
    (hv : Values (e.step g))
    (hi : ∀ i, PKOutputs.IsInterval (g.out.st.part.phys (g.out.st.ord.entry i).book))
    (hq : ∀ q, PKOutputs.IsInterval (g.out.st.part.phys (g.out.st.pend.entry q).base)) :
    Ledger X (e.step g) where
  ord := by
    rintro (i | q)
    · exact rotate g hg hr _ (ordNote g.out (.inl i)) rfl (hi (.inl i)) (hv.ord (.inl i)) (hp.ord i) (h.ord i)
    · exact rotate g hg hr _ (ordNote g.out (.inr q)) rfl (hi (.inr q)) (hv.ord (.inr q)) (hp.pend q.1) (h.pend q.1)
  pend q := rotate g hg hr _ (pendNote g.out q) rfl (hq q) (hv.pend q) (hp.pend q.1) (h.pend q.1)
  atom := by
    intro x
    have hx := hv.atom x
    refine note (e := cexStepAtom e g x) (atomNote g.out x) hx ?_
    rcases x with a | t
    · exact (h.atom a.1).mono (Partition.phys_subset_rebook Z.st.part g.part _)
    · exact opaque_safe (e := .leaf .table (g.toStrongData.Ftab t)) hx (fun _ => rfl)

variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts} {ω : Disorder}

private theorem values (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) (L j : ℕ) : Values (texCAt F γ ω L j) := by
  have hw := (QPFacts.run_inv h hω L j).1.wf
  constructor
  · intro i
    rw [QPBXTCWeightCore.csound_ord]
    exact (hw.j2.ord i).1
  · intro q
    rw [QPBXTCWeightCore.csound_pend]
    exact (hw.j2.pend q).1
  · intro a
    rw [QPBXTCWeightCore.csound_atom]
    exact ShellA.atom_supported hw a

private theorem pass_values (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) (L j : ℕ) :
    Values ((texCAt F γ ω L j).pass (F.Pr γ ω) j) := by
  have hw := (QPCI.passZ_interWF h hω L j).j2
  have he := (sound_exAt F γ ω L j).pass (P := F.Pr γ ω)
  have hh : (((texCAt F γ ω L j).pass (F.Pr γ ω) j).toT).forget =
      (exAt F γ ω L j).pass (F.Pr γ ω) := by
    rw [toT_pass (QPBXTCWeightCore.csound_atom F γ ω L j), toT_texCAt, QPBXT.forget_pass, QPBXT.forget_texAt]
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
    (hω : AJGood.UnitBox ω) (j : ℕ) (hl : Ledger X (texCAt F γ ω L j)) :
    Ledger X ((texCAt F γ ω L j).pass (F.Pr γ ω) j) := by
  have hw := (QPFacts.run_inv h hω L j).1.wf
  have hs : Stamped (texCAt F γ ω L j) := stamped_run _ _ _ _ _ _ j
  refine pass _ j hl (QPBXTCRows.book_of_wf hw) hs ?_ (pass_values h hω L j)
  intro i hi
  rw [QPBXTCWeightCore.cres_eval]
  exact WeakB.R_supp (PX.SH.withRq_valid F.bp h.valid) hw hi

private theorem run (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) (L j : ℕ) :
    ∀ k ≤ j, Ledger (St F γ ω L j) (texCAt F γ ω L k)
  | 0, _ => initial_ledger _ (values h hω L 0)
  | k+1, hk => by
    have hw := (QPFacts.run_inv h hω L (k+1)).1.wf
    refine step _ (safeZ_isGated (L := L) (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (PX.SH.withRq_valid F.bp h.valid).a_mono (F.runAt γ ω L k).1 (F.runAt γ ω L k).2).strong
      (Projection.coarsening h hk) (View.after_pass h k (Nat.le_of_succ_le hk))
      (pass_run h hω k (run h hω L j k (Nat.le_of_succ_le hk))) (values h hω L (k+1))
      (fun i => (St F γ ω L (k+1)).part.phys_interval (hw.j2.ord i).2.2)
      (fun q => (St F γ ω L (k+1)).part.phys_interval (hw.j2.pend q).2.2.2)

variable (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hω : AJGood.UnitBox ω)

include h hω in
theorem ordinary (k : ℕ) (i : (St F γ ω L k).ord.idx) :
    Safe (St F γ ω L k) ((St F γ ω L k).part.phys ((St F γ ω L k).ord.entry i).book)
      ((texCAt F γ ω L k).ord i) :=
  (run h hω L k k le_rfl).ord i

include h hω in
theorem accepted (k : ℕ) (a : Weak.AccIx (F.Pr γ ω) (St F γ ω L k)) :
    Safe (St F γ ω L k) ((St F γ ω L k).part.phys (Weak.tBook (St F γ ω L k) a.1.1 a.1.2))
      (cshellEx (F.Pr γ ω) k (texCAt F γ ω L k) a) :=
  shell _ k (run h hω L k k le_rfl) (QPBXTCRows.book_of_wf (QPFacts.run_inv h hω L k).1.wf) a

theorem pass_ord (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) (j : ℕ) (x : (QPRaise.passZ F γ ω L j).st.ord.idx)
  : Safe (St F γ ω L j) ((QPRaise.passZ F γ ω L j).st.part.phys ((QPRaise.passZ F γ ω L j).st.ord.entry x).book)
      (cexPassOrd (F.Pr γ ω) j (texCAt F γ ω L j) x) := by
  have hw := (QPFacts.run_inv h hω L j).1.wf
  have hs : Stamped (texCAt F γ ω L j) := stamped_run _ _ _ _ _ _ j
  refine raw_ord _ j (run h hω L j j le_rfl) (QPBXTCRows.book_of_wf hw) hs ?_ x
  intro i hi
  rw [QPBXTCWeightCore.cres_eval]
  exact WeakB.R_supp (PX.SH.withRq_valid F.bp h.valid) hw hi

theorem pass_pend (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) (j : ℕ) (x : (QPRaise.passZ F γ ω L j).st.pend.idx)
  : Safe (St F γ ω L j) ((QPRaise.passZ F γ ω L j).st.part.phys ((QPRaise.passZ F γ ω L j).st.pend.entry x).base)
      (cexPassPend (F.Pr γ ω) j (texCAt F γ ω L j) x) := by
  have hw := (QPFacts.run_inv h hω L j).1.wf
  have hs : Stamped (texCAt F γ ω L j) := stamped_run _ _ _ _ _ _ j
  refine raw_pend _ j (run h hω L j j le_rfl) (QPBXTCRows.book_of_wf hw) hs ?_ x
  intro i hi
  rw [QPBXTCWeightCore.cres_eval]
  exact WeakB.R_supp (PX.SH.withRq_valid F.bp h.valid) hw hi

include h hω in
theorem root {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    {cut : Note L → Bool} {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) :
    Good (St F γ ω L j) univ τ (slim τ) [] := by
  obtain ⟨_,b,_,_,bs,_,hb,_,hbs,rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
  refine joined (subset_univ _) ?_ ?_
  · exact ((offd (ordinary h hω j i)).good cut b hb _ [0,0] (by rw [Launch.atC,Launch.atC_nil])).mono
      (subset_univ _)
  · intro k
    obtain he := List.mem_singleton.mp (hbs k)
    rw [he]
    exact hidden (fun x hx => (hx (mem_univ x)).elim)

end QAEncoder.Flat
