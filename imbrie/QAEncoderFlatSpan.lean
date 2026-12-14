import imbrie.QAEncoderFlatRun
import imbrie.QAEncoderChainSpan
import imbrie.QAEncoderBirth
import imbrie.QAEncoderClock

/-! Every integral point priced by a birth clock lies in the booking
of the corresponding rotation. The projected width bound applies to
all of these points, including gaps between newborn runs. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX

namespace QAEncoder.Flat.Tariff
open Chain
variable {L : ℕ}
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder} {j : ℕ}
local notation "F" => QXFinal3.F3g Crec P q

theorem ply (hγ : (F).InRange γ)
    {i : (QPT2Cover.St F γ ω L j).ord.idx} {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx}
    (hf : QPT2Cover.CapFail F γ L ω j i t) {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t)) (QPBXTC.texShellAtC F γ ω L j i t))
    {s : ℕ} (_hs : s < j) (z : ℤ) :
    ((QR3P.ply_conjPos (slim τ).toL []).filter (Passes (L := L) (QPCodex.CellRule.physicalClock F γ L ω j i t (QPBXTCLink.cutYO F γ (2/3) L ω j i t)) (cells τ) s z)).card ≤ 2 := by
  have hc := (Flat.root (QXFinal.legal_X P.densityBound hγ) hf.1 hτ).cover
  let clk := QPCodex.CellRule.physicalClock F γ L ω j i t (QPBXTCLink.cutYO F γ (2/3) L ω j i t)
  let Q := (QR3P.ply_conjPos (slim τ).toL []).filter (Passes clk (cells τ) s z)
  have hz (p : List ℕ) (hp : p ∈ Q) : z ∈ QPBXT.img (cells τ p) := by
    obtain ⟨hp,_,x,hx,y,hy,hz⟩ := mem_filter.mp hp
    exact Launch.hull_inside (hc p hp).1 Subset.rfl
      (Launch.hull_of_between hx hy (mem_Ico.mp hz).1 (mem_Ico.mp hz).2.le)
  change Q.card ≤ 2
  rcases Q.eq_empty_or_nonempty with he | ⟨u,hu⟩
  · simp [he]
  obtain ⟨x,_,hx⟩ := QPBXBitsGeo.mem_img'.mp (hz u hu)
  apply Vision.narrow hγ hf hτ x
  · intro p hp
    obtain ⟨y,hy,hy'⟩ := QPBXBitsGeo.mem_img'.mp (hz p hp)
    have e : y = x := Fin.ext (by exact_mod_cast hy'.trans hx.symm)
    exact (hc p (mem_filter.mp hp).1).2 x (e ▸ hy)
  · intro p hp r hr hpr
    obtain ⟨u,rfl⟩ := hpr
    by_cases he : u = []
    · simp [he]
    exact (lt_irrefl s (clock_descends (QPBXTCLink.cutYO F γ (2/3) L ω j i t) _ (QPCodex.rotationTrace_texShellAtC F γ ω L j i t)
      p u s s he (mem_filter.mp hp).2.1 (mem_filter.mp hr).2.1)).elim

theorem total (hγ : (F).InRange γ)
    {i : (QPT2Cover.St F γ ω L j).ord.idx} {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx}
    (hf : QPT2Cover.CapFail F γ L ω j i t) {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t)) (QPBXTC.texShellAtC F γ ω L j i t)) :
    ∑ p ∈ QR3P.ply_conjPos (slim τ).toL [], bill (L := L) (QPCodex.CellRule.physicalClock F γ L ω j i t (QPBXTCLink.cutYO F γ (2/3) L ω j i t)) (cells τ) (QPBXEncF.newCells F γ ω L) (QPLiveM.rootS (QPBXTC.texShellAtC F γ ω L j i t)) j p ≤ 1640 * QPT2Cover.grade F γ ω L j i := by
  have ht := all_tariffs (QPBXEncF.newCells F γ ω L) (QPLiveM.rootS (QPBXTC.texShellAtC F γ ω L j i t)) j
  have hm := tracked_birth_mass hγ j i t hf
  have hm' : (∑ s ∈ range j, ((QPBXEncFChk.runsMeet ((QPBXEncF.newCells F γ ω L) s) (QPLiveM.rootS (QPBXTC.texShellAtC F γ ω L j i t))).card : ℝ)) ≤
      271 * QPT2Cover.grade F γ ω L j i := by exact_mod_cast hm
  have hw := QPLiveM.rootWinR_F3_549g hγ L ω j i t hf
  let P₀ := QR3P.ply_conjPos (slim τ).toL []
  have hsite (s : ℕ) (hs : s ∈ range j) (z : ℤ) :
      ∑ p ∈ P₀, (if Passes (L := L) (QPCodex.CellRule.physicalClock F γ L ω j i t (QPBXTCLink.cutYO F γ (2/3) L ω j i t)) (cells τ) s z p then tariff s (QPBXT.img (QPBXEncFChk.runsMeet ((QPBXEncF.newCells F γ ω L) s) (QPLiveM.rootS (QPBXTC.texShellAtC F γ ω L j i t)))) z else 0) ≤
        2 * tariff s (QPBXT.img (QPBXEncFChk.runsMeet ((QPBXEncF.newCells F γ ω L) s) (QPLiveM.rootS (QPBXTC.texShellAtC F γ ω L j i t)))) z := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (tariff_nonneg _ _ _)
    exact_mod_cast ply hγ hf hτ (mem_range.mp hs) z
  refine le_trans (b := 2 * ∑ s ∈ range j, ∑ z ∈ Chain.window (QPLiveM.rootS (QPBXTC.texShellAtC F γ ω L j i t)),
    tariff s (QPBXT.img (QPBXEncFChk.runsMeet ((QPBXEncF.newCells F γ ω L) s) (QPLiveM.rootS (QPBXTC.texShellAtC F γ ω L j i t)))) z) ?_ (by linarith only [ht,hm',hw])
  unfold bill
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun s hs => ?_
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun z _ => hsite s hs z

end QAEncoder.Flat.Tariff
