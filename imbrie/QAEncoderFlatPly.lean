import imbrie.QAEncoderFlatRun
import imbrie.QAEncoderFlatZone
import imbrie.QAEncoderBirth
import imbrie.QAEncoderClock
import imbrie.QPCodexRunCellF3

/-! # Two-chain bound for full bookings at retained rotations

Closing each booking under the newborn runs of its date does not
change its projected sites in the final partition. The width bound
therefore applies to all of those runs.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX

namespace QAEncoder.Flat
variable {L : ℕ} {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
variable {ω : Disorder} {j s : ℕ} {τ : QPBXTC.CLEx L}

theorem extend_sights {X : State L} {p : Launch.Path}
    (hc : Cover X τ (slim τ) []) (hp : p ∈ QR3P.ply_conjPos (slim τ).toL [])
    {x : Fin L} (hx : QUY1Tree.rootCell X x.val ∈ QPCodex.windowCells X (cells τ p)) :
    p ∈ Vision.sights X τ.toL x := by
  obtain ⟨y,hy,he⟩ := mem_image.mp hx
  unfold Vision.sights
  rw [← he]
  exact (hc p hp).2 y hy

private theorem zone_aux {M B : Finset (Fin L)} {X : State L} {x : Fin L}
    (hstep : ∀ y : Fin L, QPBXEncF.sameRun (QPBXT.img M) x.val y.val →
      QUY1Tree.rootCell X x.val = QUY1Tree.rootCell X y.val)
    (hx : x ∈ QPBXEncFChk.runsMeet M B) :
    QUY1Tree.rootCell X x.val ∈ QPCodex.windowCells X B := by
  obtain ⟨_, y, hy, hr⟩ := mem_filter.mp hx
  rw [hstep y hr]
  exact mem_image_of_mem _ (mem_inter.mp hy).1

theorem zone_projects (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) (hs : s < j) {x : Fin L} {B : Finset (Fin L)}
    (hx : x ∈ QPBXEncFChk.runsMeet (QPBXEncF.newCells F γ ω L s) B) :
    QUY1Tree.rootCell (QPT2Cover.St F γ ω L j) x.val ∈ QPCodex.windowCells (QPT2Cover.St F γ ω L j) B := by
  apply zone_aux (M := QPBXEncF.newCells F γ ω L s)
  · intro y _
    apply QPCodex.rootCell_eq_of_newCells_sameRun h hω hs
    assumption
  · assumption

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : QXFinal3.Par}
local notation "G" => QXFinal3.F3g Crec P q

theorem ply_two (hγ : (G).InRange γ)
    {i : (QPT2Cover.St G γ ω L j).ord.idx} {t : ShellIx (QPT2Cover.St G γ ω L j).aIdx}
    (hf : QPT2Cover.CapFail G γ L ω j i t)
    (ha : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO G γ (2/3) L ω j i t)) (QPBXTC.texShellAtC G γ ω L j i t))
    (hs : s < j) (x : Fin L) (U : Finset ℤ) :
    QR3P.plyCount (QPCodex.CellRule.physicalClock G γ L ω j i t (QPBXTCLink.cutYO G γ (2/3) L ω j i t)) (zones (QPCodex.CellRule.physicalClock G γ L ω j i t (QPBXTCLink.cutYO G γ (2/3) L ω j i t)) (QPBXEncF.newCells G γ ω L) (cells τ)) U s x (slim τ).toL [] ≤ 2 := by
  rw [QR3P.plyCount_eq_card]
  have h := QXFinal.legal_X P.densityBound hγ
  have hc := (root h hf.1 ha).cover
  apply Vision.narrow hγ hf ha x
  · intro p hp
    obtain ⟨hp,hp',hx⟩ := mem_filter.mp hp
    rw [zones_at hp'] at hx
    apply extend_sights hc hp
    apply zone_projects h hf.1 hs
    assumption
  · exact fun _ hp _ hr ht => ply_prefix_eq hp hr ht

theorem ply_mass (hγ : (G).InRange γ)
    {i : (QPT2Cover.St G γ ω L j).ord.idx} {t : ShellIx (QPT2Cover.St G γ ω L j).aIdx}
    (hf : QPT2Cover.CapFail G γ L ω j i t)
    (ha : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO G γ (2/3) L ω j i t)) (QPBXTC.texShellAtC G γ ω L j i t))
    (U : Finset ℤ) :
    ∑ s ∈ range j, ∑ x ∈ QPBXEncFChk.runsMeet ((QPBXEncF.newCells G γ ω L) s) (QPLiveM.rootS (QPBXTC.texShellAtC G γ ω L j i t)),
      QR3P.plyCount (QPCodex.CellRule.physicalClock G γ L ω j i t (QPBXTCLink.cutYO G γ (2/3) L ω j i t)) (zones (QPCodex.CellRule.physicalClock G γ L ω j i t (QPBXTCLink.cutYO G γ (2/3) L ω j i t)) (QPBXEncF.newCells G γ ω L) (cells τ)) U s x (slim τ).toL [] ≤
      542 * QPT2Cover.grade G γ ω L j i := by
  refine le_trans (b := ∑ s ∈ range j, ∑ _x ∈ QPBXEncFChk.runsMeet ((QPBXEncF.newCells G γ ω L) s) (QPLiveM.rootS (QPBXTC.texShellAtC G γ ω L j i t)), 2) ?_ ?_
  · exact sum_le_sum fun s hs => sum_le_sum fun x _ => ply_two hγ hf ha (mem_range.mp hs) x U
  · simp only [sum_const,smul_eq_mul,← sum_mul]
    have := tracked_birth_mass hγ j i t hf
    omega

end QAEncoder.Flat
