import imbrie.QAEncoderGeometry
import imbrie.QPT2Cover
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXEncF
import imbrie.QPBXTCLinkRun
import imbrie.QPBXTCWeightCoreRun
import imbrie.QR3PCells
import imbrie.QPBXEncFNest

/-! # Local reach inside the creation note of a rotation operand

The induction controls all exposed slot sets and opaque matrix footprints,
including those inside connectors. Neither the current rotation's support
nor that of an earlier rotation is part of the local reach.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW PX.RP QPT2Cover
open QPBXM QPBXT QPBXTC QPBXTC.CEx QPBXEncF QPBXTCLink QPBXTCWeightCore
open QR3P QPBXEncFNest

namespace QAEncoder
namespace Reach

variable {L : ℕ} {B D : Finset (Fin L)}

private def Safe (B : Finset (Fin L)) (e : CEx L) : Prop :=
  ∀ cut τ, τ ∈ labelingsC (stdPlanC cut) e →
    ∀ U, loc U τ.toL ⊆ img B ∧ ∀ m, Mark m τ.toL → loc U τ.toL ⊆ img m.ext

private theorem image_mono (h : B ⊆ D) : img B ⊆ img D := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := QPBXBitsGeo.mem_img'.mp hz
  exact QPBXBitsGeo.mem_img'.mpr ⟨x, h hx, rfl⟩

private theorem Safe.mono {e : CEx L} (hs : Safe B e) (h : B ⊆ D) : Safe D e := by
  intro cut τ hτ U
  have ht := hs cut τ hτ U
  exact ⟨ht.1.trans (image_mono h), ht.2⟩

private theorem hidden {e : CEx L} (h : MFI.SupportedOn B (ceval e)) (U : Finset ℤ) :
    loc U (CLEx.opq e).toL ⊆ img B := by
  intro z hz
  change z ∈ U ∩ ndS (ceval e) at hz
  obtain ⟨x, hx, rfl⟩ := QPBXBitsGeo.mem_img'.mp (mem_inter.mp hz).2
  refine QPBXBitsGeo.mem_img'.mpr ⟨x, ?_, rfl⟩
  obtain ⟨u, v, huv, hne⟩ := (mem_filter.mp hx).2
  by_contra hout
  exact huv (LLAStep.supported_entry_zero h hout hne)

private theorem opaque_safe {e : CEx L} (h : MFI.SupportedOn B (ceval e))
    (ht : ∀ cut, labelingsC (stdPlanC cut) e = [.opq e]) : Safe B e := by
  intro cut τ hτ U
  rw [ht, List.mem_singleton] at hτ
  subst τ
  exact ⟨hidden h U, fun _ h => False.elim h⟩

private theorem note {e : CEx L} (d : Note L) (hd : d.ext = B)
    (hs : MFI.SupportedOn B (ceval (.note d e))) (he : Safe B e) : Safe B (.note d e) := by
  intro cut τ hτ U
  rw [labelingsC] at hτ
  split at hτ
  · obtain rfl := List.mem_singleton.mp hτ
    exact ⟨hidden hs U, fun _ h => False.elim h⟩
  · obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
    obtain ⟨hb, hm⟩ := he cut a ha U
    simp only [CLEx.toL, stdPlanC, loc, QPBXBitsGeo.img_empty, empty_union, Mark]
    refine ⟨hb, ?_⟩
    rintro m (⟨rfl, _⟩ | h)
    · rwa [hd]
    · exact hm _ h

private theorem rotate {e : CEx L} (V : Op L) (h : Safe B e) : Safe B (.conj V e) := by
  intro cut τ hτ U
  obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
  simpa only [CLEx.toL, stdPlanC, loc, QPBXBitsGeo.img_empty, empty_union, Mark] using h cut a ha U

private theorem pinch {e : CEx L} (h : Safe B e) : Safe B (.pinch e) := by
  intro cut τ hτ U
  obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
  simp only [CLEx.toL, stdPlanC, loc, QPBXBitsGeo.img_empty, empty_union, Mark]
  exact ⟨(h cut a ha U).1, fun _ h => False.elim h⟩

private theorem offd {e : CEx L} (h : Safe B e) : Safe B (.offd e) := by
  intro cut τ hτ U
  obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
  simp only [CLEx.toL, stdPlanC, loc, QPBXBitsGeo.img_empty, empty_union, Mark]
  exact ⟨(h cut a ha U).1, fun _ h => False.elim h⟩

private theorem window {σ : SInfo L} {c κ} {e : CEx L} {n : ℕ} {nums : Fin n → NumD L}
    {cs : Fin n → CEx L} (hs : σ.S ⊆ B) (he : Safe B e) (hc : ∀ i, Safe B (cs i)) :
    Safe B (.shell σ c κ e n nums cs) := by
  intro cut τ hτ U
  obtain ⟨_, a, _, _, as, _, ha, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
  refine ⟨?_, fun _ h => False.elim h⟩
  simp only [CLEx.toL, stdPlanC, loc, QPBXBitsGeo.img_empty, empty_union]
  refine union_subset (union_subset (image_mono hs) (he cut a ha U).1) ?_
  intro z hz
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hz
  exact (hc i cut _ (has i) U).1 hi

private theorem word {c : ℝ} {e : CEx L} {n : ℕ} {sh : Fin n → CEx L}
    (hno : ∀ V, e ≠ .leaf .ref V) (he : Safe B e) (hc : ∀ i, Safe B (sh i)) :
    Safe B (.word c e n sh) := by
  intro cut τ hτ U
  obtain ⟨_, a, _, _, as, _, ha, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
  refine ⟨?_, fun _ h => False.elim h⟩
  have hk (k : ℕ) : (stdPlanC cut).kidSites (.word c e n sh) k = ∅ := by
    cases e with
    | leaf l V => cases l <;> first | rfl | exact (hno _ rfl).elim
    | _ => rfl
  simp only [CLEx.toL, loc, hk, QPBXBitsGeo.img_empty, empty_union]
  refine union_subset (he cut a ha U).1 ?_
  intro z hz
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hz
  exact (hc i cut _ (has i) U).1 hi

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

private theorem shell (h : Ledger e) (hb : I1RPShell.Book Y) (a : Weak.AccIx P Y.st) :
    Safe (Y.st.part.phys (Weak.tBook Y.st a.1.1 a.1.2)) (cshellEx P j e a) := by
  refine window (sinfo_S_sub_tBook P j hb a) (offd ?_) (fun k => ?_)
  · exact (h.ord _).mono (Y.st.part.phys_mono (QUTreeWord.book_sub_tBook _ _ _))
  · exact (h.atom _).mono (Y.st.part.phys_mono (QUTreeWord.conn_sub_tBook _ _ _ (List.get_mem _ _)))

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
    (fun k => (shell P j h hb _).mono (phys_tBook_sub_wBook P w k))

private theorem raw_ord (h : Ledger e) (hb : I1RPShell.Book Y) (hs : Stamped e)
    (hr : Residual P j e) (x : (gpassZ P Y).st.ord.idx) :
    Safe ((gpassZ P Y).st.part.phys ((gpassZ P Y).st.ord.entry x).book) (cexPassOrd P j e x) := by
  rcases x with i | w
  · exact h.ord i.1
  · exact raw_word P j h hb hs hr w.1

private theorem raw_pend (h : Ledger e) (hb : I1RPShell.Book Y) (hs : Stamped e)
    (hr : Residual P j e) (x : (gpassZ P Y).st.pend.idx) :
    Safe ((gpassZ P Y).st.part.phys ((gpassZ P Y).st.pend.entry x).base) (cexPassPend P j e x) := by
  rcases x with ((q | i | w | w) | z)
  · exact h.pend q
  · exact opaque_safe (hr i.1 i.2) (fun _ => rfl)
  · exact raw_word P j h hb hs hr w.1
  · refine word (no_ref (hs.pend _)) ((h.pend _).mono (Y.st.part.phys_mono subset_union_left)) ?_
    exact fun k => (shell P j h hb _).mono (phys_shell_sub_ext P w.shells _ k)
  · refine word (by intro V hV; cases hV)
      ((opaque_safe (hr z.seed z.seed_sel) (fun _ => rfl)).mono (Y.st.part.phys_mono subset_union_left)) ?_
    exact fun k => (shell P j h hb _).mono (phys_shell_sub_ext P z.shells _ k)

private theorem pass (h : Ledger e) (hb : I1RPShell.Book Y) (hs : Stamped e)
    (hr : Residual P j e) (hv : Values (e.pass P j)) : Ledger (e.pass P j) where
  ord := by
    intro x
    refine note (e := cexPassOrd P j e x) (ordNote (gpassZ P Y) x) rfl (hv.ord x) ?_
    exact raw_ord P j h hb hs hr x
  pend := by
    intro x
    refine note (e := cexPassPend P j e x) (pendNote (gpassZ P Y) x) rfl (hv.pend x) ?_
    exact raw_pend P j h hb hs hr x
  atom := by
    intro x
    refine note (e := cexPassAtom P e x) (atomNote (gpassZ P Y) x) rfl (hv.atom x) ?_
    rcases x with a | i
    · exact h.atom a
    · exact pinch (h.ord i.1)
end Pass

private theorem start (Y : GState L) (hv : Values (CExP.start Y)) : Ledger (CExP.start Y) where
  ord i := note (ordNote Y i) rfl (hv.ord i)
    (opaque_safe (e := .leaf .start (Y.st.ord.entry i).op) (hv.ord i) (fun _ => rfl))
  pend q := note (pendNote Y q) rfl (hv.pend q)
    (opaque_safe (e := .leaf .start (Y.st.pend.entry q).op) (hv.pend q) (fun _ => rfl))
  atom a := note (atomNote Y a) rfl (hv.atom a)
    (opaque_safe (e := .leaf .start (Y.st.atom a).op) (hv.atom a) (fun _ => rfl))

private theorem step {Z : GState L} {e : CExP Z} (g : GData Z)
    (h : Ledger e) (hv : Values (e.step g)) : Ledger (e.step g) where
  ord := by
    intro x
    refine note (e := cexStepOrd e g x) (ordNote g.out x) rfl (hv.ord x) ?_
    rcases x with i | q
    · exact rotate _ ((h.ord _).mono (Partition.phys_subset_rebook Z.st.part g.part _))
    · exact rotate _ ((h.pend _).mono (Partition.phys_subset_rebook Z.st.part g.part _))
  pend q := note (pendNote g.out q) rfl (hv.pend q)
    (rotate _ ((h.pend _).mono (Partition.phys_subset_rebook Z.st.part g.part _)))
  atom := by
    intro x
    have hx := hv.atom x
    refine note (e := cexStepAtom e g x) (atomNote g.out x) rfl hx ?_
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
  | j+1 => step _ (pass_run h hω L j (run h hω L j)) (values h hω L (j+1))

theorem inside (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {cut : Note L → Bool} {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) (p : List ℕ) :
    ReachInside τ.toL p := by
  intro V S z z' b hp m hm
  let P (_ : ℕ) (e : CEx L) := ∃ B, Safe B e
  have hp' (s : ℕ) := pass_run h hω L s (run h hω L s)
  have hr := QPCodex.allAt_texShellAtC F γ ω L P
    (fun s i => ⟨_, (hp' s).ord i⟩) (fun s q _ => ⟨_, (hp' s).pend q⟩) j i t
  obtain ⟨_, _, a, _, ⟨_, ha⟩, hlabel, rfl, rfl⟩ :=
    QPCodex.CellRule.operand_at_rotation cut P _ _ hr τ hτ p V S z z' b hp
  have hloc := (ha cut a hlabel (usubF τ.toL)).2 m hm
  simp only [locAt_of hp, loc, QPBXBitsGeo.img_empty, empty_union]
  intro x hx
  obtain ⟨y, hy, hxy⟩ := QPBXBitsGeo.mem_img'.mp (hloc (mem_filter.mp hx).2)
  have he : y = x := Fin.ext (by exact_mod_cast hxy)
  exact he ▸ hy

/-- Containment for the whole unreduced accepted shell, including its connectors. -/
theorem accepted_loc (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) (j : ℕ) (a : Weak.AccIx (F.Pr γ ω) (St F γ ω L j))
    {cut : Note L → Bool} {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (cshellEx (F.Pr γ ω) j (texCAt F γ ω L j) a))
    (U : Finset ℤ) :
    loc U τ.toL ⊆ img ((St F γ ω L j).part.phys (Weak.tBook (St F γ ω L j) a.1.1 a.1.2)) :=
  (shell _ j (run h hω L j) (QPBXTCRows.book_of_wf (QPFacts.run_inv h hω L j).1.wf)
    a cut τ hτ U).1

end Reach
end QAEncoder
