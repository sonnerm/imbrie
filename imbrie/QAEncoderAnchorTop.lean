import imbrie.QAEncoderAnchorRate
import imbrie.QAEncoderDigitLayout

/-! At the outermost shell, include the left endpoint of the key in
the interval. Its logarithm is still linear in the final clock. -/

set_option autoImplicit false
noncomputable section
open Finset ImbrieModel PX

namespace QAEncoder.Anchors
open Digits (size)
variable {L : ℕ}

theorem insert_hull {U : Finset ℤ} {c : ℤ} {r : ℕ}
    (hn : U.Nonempty) (hh : QPBXFlow.hullLen U ≤ r) (hd : |U.min' hn - c| < (r : ℤ)) :
    QPBXFlow.hullLen (insert c U) ≤ 2*r := by
  let H := insert c U
  have hH : H.Nonempty := ⟨c,mem_insert_self _ _⟩
  rw [QPBXFlow.hullLen, dite_eq_left hn] at hh
  rw [QPBXFlow.hullLen, dite_eq_left hH]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hd
  have hlo (x : ℤ) (hx : x ∈ H) : U.min' hn - r ≤ x := by
    rcases mem_insert.mp hx with rfl | hx
    · omega
    · have := min'_le U x hx; omega
  have hhi (x : ℤ) (hx : x ∈ H) : x < U.min' hn + r := by
    rcases mem_insert.mp hx with rfl | hx
    · omega
    · have := le_max' U x hx; omega
  have hmin := hlo _ (min'_mem H hH)
  have hmax := hhi _ (max'_mem H hH)
  change (H.max' hH - H.min' hH).toNat + 1 ≤ _
  omega

theorem root_rate (j : ℕ) {H : Finset ℤ} {n : ℕ}
    (hw : QPBXFlow.hullLen H ≤ 2 * QPBXBitsGeo.Rρ 21 (j+1)) (hn : unit j ≤ n) :
    6 * (size H : ℝ) + (rate j * n + 6 * j * size H) ≤ 512 * n := by
  have hb : (size H : ℝ) ≤ (j:ℝ) + 24 := by
    have hx : size H ≤ j+24 := by
      apply QPT2Cat.nbits_le_of_lt_pow
      apply lt_of_le_of_lt hw
      rw [QPBXBitsGeo.Rρ,mul_comm,← pow_succ]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact_mod_cast hx
  have hu := unit_pos j
  have hm : (unit j : ℝ) ≤ n := by exact_mod_cast hn
  have he : 19600 + 2000*(j:ℝ) + 100*(j:ℝ)^2 ≤ (512-rate j)*n := by
    rw [rate,sub_sub_cancel]
    have hp : (0:ℝ) ≤ (19600 + 2000*j + 100*j^2) / unit j := by positivity
    exact le_trans (div_mul_cancel₀ _ hu.ne').symm.le (mul_le_mul_of_nonneg_left hm hp)
  nlinarith only [he,hb,Nat.cast_nonneg (α := ℝ) j,sq_nonneg (j:ℝ),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) j)]

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F" => QXFinal3.F3g Crec P QUConst.qStar

theorem root_host (hγ : (F).InRange γ) {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {a : QPBXTC.CLEx L}
    (ha : a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t)) (QPBXTC.texShellAtC F γ ω L j i t)) :
    QPBXFlow.hullLen (insert (CD.lo (QPT2Cover.key F γ ω L j i)+1) (QPBXEncF.usubF a.toL)) ≤
      2 * QPBXBitsGeo.Rρ 21 (j+1) := by
  have hl := QXFinal.legal_X P.densityBound hγ
  let σ := QPBXT.sinfo ((F).Pr γ ω) j ((F).runAt γ ω L j).1 i t
  have hu : QPBXEncF.usubF a.toL = QPBXT.img σ.S := QPCodex.tracked_eq_rootWindow hl hf.1 j i t _ ha
  obtain ⟨site,_⟩ := (QPT2Cover.St F γ ω L j).part.phys_nonempty
    ((QPBXTCRows.book_of_wf (QUWt.wf_runAt hl hf.1 L j)).ord i).1
  have hn : (QPBXT.img σ.S).Nonempty := QPBXBitsGeo.img_nonempty (QPBXW3.winS_nonempty _ _ _ _ site)
  rw [hu]
  apply insert_hull hn (QPBXBitsInv.rootWin_F3g hγ (by decide : 16 ≤ 21) L ω j i t hf)
  have hx := QPBXBitsInv.rootOff_F3g hγ le_rfl L ω j i t hf
  change |QPBXBitsGeo.smin σ.S - _| < _ at hx
  rwa [QPBXBitsGeo.smin, dite_eq_left hn] at hx

end QAEncoder.Anchors
