import imbrie.QAEncoderFlatPly

/-! # Total mask size and total rotation-window cost

Use the same count for two kinds of charge. Every mask point lies
on a newborn run meeting both the booking and the tracked window.
Every hull produced by the rotation ports stays in these runs.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX

namespace QAEncoder.Flat
variable {L : ℕ} {V : Op L} {U R : Finset ℤ} {W B M : Finset (Fin L)}

def allowance (clk : QPCodex.CellRule.Clocks) (N : ℕ → Finset (Fin L)) (j : ℕ)
    (C : QPCodex.CellRule.Cells L) (W : Finset (Fin L)) (p : Launch.Path) : ℕ :=
  ∑ s ∈ range j, ∑ x ∈ QPBXEncFChk.runsMeet (N s) W, if clk p = some s ∧ x ∈ zones clk N C p then 1 else 0

private theorem at_date {clk : QPCodex.CellRule.Clocks} {N : ℕ → Finset (Fin L)}
    {j s : ℕ} {C : QPCodex.CellRule.Cells L} {p : Launch.Path} (hs : s < j) (hp : clk p = some s) :
    allowance clk N j C W p = (QPBXEncFChk.runsMeet (N s) W ∩ QPBXEncFChk.runsMeet (N s) (C p)).card := by
  unfold allowance
  rw [sum_eq_single s]
  · simp only [zones_at hp,hp,true_and]
    rw [sum_boole]
    exact congrArg card (show (QPBXEncFChk.runsMeet (N s) W).filter (· ∈ QPBXEncFChk.runsMeet (N s) (C p)) =
      QPBXEncFChk.runsMeet (N s) W ∩ QPBXEncFChk.runsMeet (N s) (C p) by ext; simp only [mem_filter, mem_inter])
  · intro b _ hb
    refine sum_eq_zero fun x _ => ?_
    have : ¬ (clk p = some b) := by
      rw [hp]; intro h; exact hb (Option.some.inj h).symm
    simp only [this, false_and, ↓reduceIte]
  · exact fun hb => (hb (mem_range.mpr hs)).elim

private theorem mask_price (hU : U = QPBXT.img W) (hV : QPBXEncF.ndS V ⊆ QPBXT.img M) :
    (QPCodex.CellRule.mask V B U R).card ≤ (QPBXEncFChk.runsMeet M W ∩ QPBXEncFChk.runsMeet M B).card := by
  have hmask : QPCodex.CellRule.mask V B U R ⊆ QPBXT.img (QPBXEncFChk.runsMeet M W ∩ QPBXEncFChk.runsMeet M B) := by
    refine (subset_inter ?_ (in_zone hV)).trans meet_image
    refine touches (inter_subset_left.trans (inter_subset_right.trans hV)) ?_
    rw [← hU]; exact inter_subset_left.trans inter_subset_left
  refine (card_le_card hmask).trans ?_
  have hi (D : Finset (Fin L)) : QPBXT.img D = D.image (fun x : Fin L => (x.val : ℤ)) := by
    ext z; exact QPBXBitsGeo.mem_img'.trans mem_image.symm
  rw [hi]; exact card_image_le

private theorem side_price (hU : U = QPBXT.img W) (hV : QPBXEncF.ndS V ⊆ QPBXT.img M) (ch : Finset ℤ) :
    QREBGuide.hullSum (QPBXEncF.ndS V) (ch ∩ QPCodex.CellRule.mask V B U R) ≤
      (QPBXEncFChk.runsMeet M W ∩ QPBXEncFChk.runsMeet M B).card := by
  refine QR3P.rw3_hull _ _ _ (filter_subset _ _) (QR3P.rw3_closed _ _) hV ?_
    (inter_subset_right.trans (in_zone hV)) ?_
  · exact inter_subset_right.trans (inter_subset_left.trans inter_subset_right)
  · rw [← hU]
    exact inter_subset_right.trans (inter_subset_left.trans inter_subset_left)

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder} {j : ℕ}
local notation "G" => QXFinal3.F3g Crec P q

private theorem aggregate (hγ : (G).InRange γ)
    {i : (QPT2Cover.St G γ ω L j).ord.idx} {t : ShellIx (QPT2Cover.St G γ ω L j).aIdx}
    (hf : QPT2Cover.CapFail G γ L ω j i t) {τ : QPBXTC.CLEx L}
    (ha : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO G γ (2/3) L ω j i t))
      (QPBXTC.texShellAtC G γ ω L j i t))
    (n : ℕ) (f : Launch.Path → Op L → Finset ℤ → ℕ)
    (h : ∀ p V R M, QPBXEncF.ndS V ⊆ QPBXT.img M →
      f p V R ≤ n * (QPBXEncFChk.runsMeet M (QPLiveM.rootS (QPBXTC.texShellAtC G γ ω L j i t)) ∩
        QPBXEncFChk.runsMeet M (cells τ p)).card) :
    QPCodex.CellRule.rotationCharge f (QPBXEncF.usubF (slim τ).toL) (slim τ).toL [] ≤
      n * 542 * QPT2Cover.grade G γ ω L j i := by
  have hh := QREBGuide.rotationCharge_le_at f
    (fun p _ _ => ∑ _k : Fin n, allowance
      (QPCodex.CellRule.physicalClock G γ L ω j i t (QPBXTCLink.cutYO G γ (2/3) L ω j i t))
      (QPBXEncF.newCells G γ ω L) j (cells τ) (QPLiveM.rootS (QPBXTC.texShellAtC G γ ω L j i t)) p)
    (QPBXEncF.usubF (slim τ).toL) (slim τ).toL
    (fun p V S z z' b hp => by
      obtain ⟨s,hs,hc,hv⟩ := (position ha hp).born
      rw [at_date hs hc,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
      exact h p V _ _ hv) (slim τ).toL [] (QPBXEncG.atP_nil _)
  refine hh.trans ?_
  rw [QPCodex.RotationMask.rotationCharge_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,Nat.mul_assoc]
  refine Nat.mul_le_mul_left n ?_
  unfold allowance
  rw [QPCodex.RotationMask.rotationCharge_sum]
  refine le_trans ?_ (ply_mass hγ hf ha (QPBXEncF.usubF (slim τ).toL))
  refine sum_le_sum fun s _ => ?_
  rw [QPCodex.RotationMask.rotationCharge_sum]
  exact le_rfl

theorem masks (hγ : (G).InRange γ)
    {i : (QPT2Cover.St G γ ω L j).ord.idx} {t : ShellIx (QPT2Cover.St G γ ω L j).aIdx}
    (hf : QPT2Cover.CapFail G γ L ω j i t) {τ : QPBXTC.CLEx L}
    (ha : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO G γ (2/3) L ω j i t))
      (QPBXTC.texShellAtC G γ ω L j i t)) :
    QPCodex.RotationMask.maskMass (cells τ) (QPBXEncF.usubF (slim τ).toL) (slim τ).toL [] ≤
      542 * QPT2Cover.grade G γ ω L j i := by
  have hu : QPBXEncF.usubF (slim τ).toL = QPBXT.img (QPLiveM.rootS (QPBXTC.texShellAtC G γ ω L j i t)) :=
    (tracked τ).trans (QPCodex.tracked_eq_rootWindow (QXFinal.legal_X P.densityBound hγ) hf.1 j i t _ ha)
  refine aggregate hγ hf ha 1 (fun p T R => (QPCodex.CellRule.mask T (cells τ p) (QPBXEncF.usubF (slim τ).toL) R).card) ?_
  intro p V R M hv
  rw [one_mul]
  exact mask_price hu hv

theorem windows (hγ : (G).InRange γ)
    {i : (QPT2Cover.St G γ ω L j).ord.idx} {t : ShellIx (QPT2Cover.St G γ ω L j).aIdx}
    (hf : QPT2Cover.CapFail G γ L ω j i t) {τ : QPBXTC.CLEx L}
    (ha : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO G γ (2/3) L ω j i t))
      (QPBXTC.texShellAtC G γ ω L j i t)) (g : QPBXEncF.Gd) :
    QREBGuide.rotWin (cells τ) (QPBXEncF.usubF (slim τ).toL) g (slim τ).toL [] ≤
      1084 * QPT2Cover.grade G γ ω L j i := by
  have hu : QPBXEncF.usubF (slim τ).toL = QPBXT.img (QPLiveM.rootS (QPBXTC.texShellAtC G γ ω L j i t)) :=
    (tracked τ).trans (QPCodex.tracked_eq_rootWindow (QXFinal.legal_X P.densityBound hγ) hf.1 j i t _ ha)
  refine aggregate hγ hf ha 2 (fun p T R =>
    QREBGuide.hullSum (QPBXEncF.ndS T) (g.chI p ∩ QPCodex.CellRule.mask T (cells τ p) (QPBXEncF.usubF (slim τ).toL) R) +
    QREBGuide.hullSum (QPBXEncF.ndS T) (g.chO p ∩ QPCodex.CellRule.mask T (cells τ p) (QPBXEncF.usubF (slim τ).toL) R)) ?_
  intro p V R M hv
  rw [two_mul]
  exact Nat.add_le_add (side_price hu hv _) (side_price hu hv _)

end QAEncoder.Flat
