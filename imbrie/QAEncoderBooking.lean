import imbrie.QPBXBitsInv
import imbrie.QPBXEncFChk

/-! A charged opaque factor only costs a hull of its changed sites.
The estimate uses the register at the creation clock. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.RS QPBXEncFChk

namespace QAEncoder.Opaque
variable {L : ℕ}

theorem diagonal {V : Op L} (h : V.IsDiag) : QPBXEncF.ndS V = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := QPBXBitsGeo.mem_img'.mp hz
  obtain ⟨u, v, huv, hne⟩ := (mem_filter.mp hx).2
  exact huv (h (fun e => hne (e ▸ rfl)))

theorem interval {X0 : State L} {B : Finset (Fin X0.part.n)} {V : Op L} {M : ℕ}
    (hb : X0.part.IsBooking B) (hs : MFI.SupportedOn (X0.part.phys B) V)
    (hc : (X0.part.phys B).card ≤ M) : QPBXFlow.hullLen (QPBXEncF.ndS V) ≤ M := by
  let D := univ.filter fun s : Fin L => ∃ u v : Config L, V u v ≠ 0 ∧ u s ≠ v s
  by_cases h : D.Nonempty
  · refine QPBXBitsInv.hull_le_of_interval (X0.part.phys_interval hb) hc h ?_
    intro x hx
    obtain ⟨u, v, huv, hne⟩ := (mem_filter.mp hx).2
    by_contra hout
    exact huv (LLAStep.supported_entry_zero hs hout hne)
  · change QPBXFlow.hullLen (QPBXT.img D) ≤ M
    rw [not_nonempty_iff_eq_empty.mp h, img_empty', hullLen_empty]
    exact Nat.zero_le _

private theorem scale {m n s c : ℕ} (hn : n ≤ 30 * m)
    (hs : 19 / 20 * (s : ℝ) ≤ m)
    (hc : (c : ℝ) ≤ 4 / 3 * ((n : ℝ) + 216 * s / (17 / 10))) :
    c ≤ 219 * m := by
  have hn' : (n : ℝ) ≤ 30 * m := by exact_mod_cast hn
  have hc' : (c : ℝ) ≤ 219 * m := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact_mod_cast hc'

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder}
local notation "F" => QXFinal3.F3g Crec P q
local notation "A" => QPRun.RuleFam.Pr F γ ω
local notation "X" k => QPT2Cover.St F γ ω L k

theorem booking_length (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω)
    {k : ℕ} {Y : State L} (hp : PCoh Y ((F).runAt γ ω L k).2)
    {B : Finset (Fin Y.part.n)} {m : ℕ}
    (hb : Y.part.IsBooking B)
    (hc : B.card ≤ 30 * m) (hm : (A).ashell (k + 1) ≤ m) :
    (Y.part.phys B).card ≤ 219 * m := by
  have hl := QXFinal.legal_X P.densityBound hγ
  have hw := (QPFacts.run_inv hl hω L k).2.2
  have hscale : 19 / 20 * ((F).par.a (k + 1) : ℝ) ≤ m :=
    (hl.beta k).trans (by exact_mod_cast hm)
  exact scale hc hscale (QUPortLen.phys_card_le hw hp _ hb)

theorem booking (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω)
    {k : ℕ} {Y : State L} (hp : PCoh Y ((F).runAt γ ω L k).2)
    {B : Finset (Fin Y.part.n)} {V : Op L} {m : ℕ}
    (hb : Y.part.IsBooking B) (hs : MFI.SupportedOn (Y.part.phys B) V)
    (hc : B.card ≤ 30 * m) (hm : (A).ashell (k + 1) ≤ m) :
    QPBXFlow.hullLen (QPBXEncF.ndS V) ≤ 219 * m := by
  exact interval (X0 := Y) hb hs (booking_length hγ hω hp hb hc hm)

theorem ordinary (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (k : ℕ) (i : (X k).ord.idx) :
    QPBXFlow.hullLen (QPBXEncF.ndS ((X k).ord.entry i).op) ≤ 219 * ((X k).ord.entry i).grade := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
  obtain ⟨hg, hr, _⟩ := QPFacts.run_inv h hω L k
  have hi := hg.wf.j2.ord i
  refine booking hγ hω hr.part hi.2.2 hi.1
    ((hg.wf.j3.ord i).trans (Nat.mul_le_mul_right _ (show 3 ≤ 30 from by decide))) ?_
  have hf : (A).ashell (X k).k ≤ ((X k).ord.entry i).grade :=
    (Params.ashell_le_a hp _).trans (hg.wf.j4.ord i)
  rwa [QPKeys.clock] at hf

theorem residual (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (k : ℕ)
    (i : (X k).ord.idx) (hi : i ∈ Weak.sel A (X k)) :
    QPBXFlow.hullLen (QPBXEncF.ndS (Weak.R A (X k) i)) ≤ 219 * ((X k).ord.entry i).grade := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
  obtain ⟨hg, hr, _⟩ := QPFacts.run_inv h hω L k
  refine booking hγ hω hr.part (WeakB.base_booking A ω 0 hp hg.wf hi)
    (WeakB.R_supp hp hg.wf hi) (PW.base_card' A ω 0 hp hg.wf i hi) ?_
  have hf : (A).ashell (X k).k ≤ ((X k).ord.entry i).grade :=
    (Params.ashell_le_a hp _).trans (hg.wf.j4.ord i)
  rwa [QPKeys.clock] at hf

theorem crowded (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (k : ℕ)
    (i : (X k).ord.idx) (hc : Weak.Crowded A (X k) i) :
    QPBXFlow.hullLen (QPBXEncF.ndS ((X k).ord.entry i).op) ≤ 219 * Weak.reset A (X k) i := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
  obtain ⟨hg, hr, _⟩ := QPFacts.run_inv h hω L k
  have hi := hg.wf.j2.ord i
  have hbook := QUPortLen.s_mul_reset_ge A (X k) (show 1 ≤ 3 from by decide) hc
  refine booking hγ hω hr.part hi.2.2 hi.1
    (hbook.trans (Nat.mul_le_mul_right _ (show 3 ≤ 30 from by decide))) ?_
  have hf : (A).ashell (X k).k ≤ Weak.reset A (X k) i :=
    Weak.ashell_le_reset' A (X k) hp (hg.wf.j4.ord i)
  rwa [QPKeys.clock] at hf

end QAEncoder.Opaque
