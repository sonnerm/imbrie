import imbrie.QRLEFactsZone
import imbrie.QRLEFactsPad
import imbrie.QPRun

/-! # QRLEFactsZoneArith · `ZoneArith` at `F3g` -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP QPRun

namespace QRLE

/-- Abstract form: schedule `aT`, box parameters `⟨12145, 210, _, _, 1⟩`, guard `216 aT`;
overhangs `Da = 617 aT`, `Cw = gk`, `Dr = d aT` with `d ≤ 2000`. -/
theorem zoneArith_of_aT (F : RuleFam) (γ : ℝ) (ha : (F.P γ).a = QPConstEx.aT)
    (hK : F.bp.Kcmp = 12145) (hC : F.bp.Cinv = 210) (hk0 : F.bp.k0 = 1)
    (hg : ∀ k, QUGSep.gk F.par k = 216 * QPConstEx.aT (k + 1)) {d : ℕ} (hd : d ≤ 2000) :
    ZoneArith F γ (fun j => 617 * QPConstEx.aT (j + 1)) (fun j => QUGSep.gk F.par j)
      (fun j => d * QPConstEx.aT (j + 1)) := by
  have hpa := padArith_of_aT F γ ha hK hC hk0 hg
  have hmono : ∀ {x y : ℕ}, x ≤ y → QPConstEx.aT x ≤ QPConstEx.aT y := fun h => aT_mono_pad h
  have hpB : ∀ n, padB F γ n = 12355 * QPConstEx.aT n + reach F.bp (F.P γ) n + 3 := by
    intro n; unfold padB; rw [ha, hK, hC]; omega
  have hr : ∀ x y, 1 ≤ x → x ≤ y → reach F.bp (F.P γ) x ≤ reach F.bp (F.P γ) y := by
    intro x y hx hxy
    unfold reach
    rw [ha, hk0]
    exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hxy)
  have hr2 : ∀ n, reach F.bp (F.P γ) (n + 1 + 1) =
      reach F.bp (F.P γ) (n + 1) + (210 + 12145 + 3) * QPConstEx.aT (n + 1) := by
    intro n
    unfold reach
    rw [ha, hk0, hC, hK, Finset.sum_Ico_succ_top (by omega)]
  have ha1 : QPConstEx.aT 1 = 40 := QPConstEx.aT_one
  have ha2 : QPConstEx.aT 2 = 72 := by
    have := QPConstEx.aT_succ_succ 0
    rw [ha1] at this; simpa using this
  have hrec : ∀ n, 5 * QPConstEx.aT (n + 1 + 1) ≤ 9 * QPConstEx.aT (n + 1) := by
    intro n; rw [QPConstEx.aT_succ_succ]; omega
  have hlow : ∀ n, 40 ≤ QPConstEx.aT (n + 1) := by
    intro n; have := hmono (show 1 ≤ n + 1 by omega); omega
  have hrK : ∀ b : PX.FH.BirthRec, ∀ n, rK F γ b (n + 1) = padB F γ (b.k + 1) - padB F γ (n + 1) -
      QUGSep.gk F.par n := fun b n => rfl
  have hrK0 : ∀ b : PX.FH.BirthRec, rK F γ b 0 = padB F γ (b.k + 1) := fun b => rfl
  have hrKm : ∀ b : PX.FH.BirthRec, ∀ j, rKm F γ b j =
      rK F γ b j - 12145 * QPConstEx.aT (j + 1) / 2 := by
    intro b j; unfold rKm; rw [hK, ha]
  -- pad monotone
  have hpm : ∀ x y, 1 ≤ x → x ≤ y → padB F γ x ≤ padB F γ y := by
    intro x y hx hxy
    have := hr x y hx hxy; have := hmono hxy
    rw [hpB x, hpB y]; omega
  have hanti : ∀ b : PX.FH.BirthRec, ∀ n, rK F γ b (n + 1) ≤ rK F γ b n := by
    intro b n
    rcases n with _ | n
    · rw [hrK, hrK0]; omega
    · rw [hrK, hrK, hg, hg]
      have h1 := hpB (n + 1 + 1); have h2 := hpB (n + 1); have h3 := hr2 n
      have h4 := hmono (show n + 1 ≤ n + 1 + 1 by omega)
      omega
  refine fun b => ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have hd' : d * QPConstEx.aT (j + 1) ≤ 2000 * QPConstEx.aT (j + 1) :=
      Nat.mul_le_mul_right _ hd
    have hl := hlow j
    rw [hrKm]
    show _ + 2 * (617 * QPConstEx.aT (j + 1) + QUGSep.gk F.par j +
      d * QPConstEx.aT (j + 1) + 2) ≤ _
    rw [hg]
    rcases j with _ | j
    · rw [hrK0]
      have e1 : QPConstEx.aT (0 + 1) = 40 := ha1
      have h1 := hpB (b.k + 1)
      have h2 := hmono (show 1 ≤ b.k + 1 by omega)
      omega
    · rw [hrK, hg]
      have hP := hpa j b.k (by omega)
      have hP2 := hpm (j + 1 + 1) (b.k + 1) (by omega) (by omega)
      have h1 := hpB (j + 1 + 1); have h2 := hpB (j + 1); have h3 := hr2 j
      have h4 := hmono (show j + 1 ≤ j + 1 + 1 by omega)
      have h5 := hrec j
      rw [hg] at hP
      omega
  · intro j hj
    rw [hrKm, hg, hg]
    rcases j with _ | j
    · rw [hrK0, hrK, hg]
      have hP := hpa 0 b.k hj
      rw [hg] at hP
      have e1 : QPConstEx.aT (0 + 1) = 40 := ha1
      have e2 : QPConstEx.aT (0 + 1 + 1) = 72 := ha2
      have h1 := hpB (0 + 1)
      have h2 := hmono (show 1 ≤ b.k + 1 by omega)
      have h3 := hpB (b.k + 1)
      omega
    · rw [hrK, hrK, hg, hg]
      have hP := hpa (j + 1) b.k hj
      rw [hg] at hP
      have hP2 := hpa j b.k (by omega)
      rw [hg] at hP2
      have h1 := hpB (j + 1 + 1); have h2 := hpB (j + 1); have h3 := hr2 j
      have h4 := hmono (show j + 1 ≤ j + 1 + 1 by omega)
      have h5 := hrec j; have h6 := hrec (j + 1)
      have h7 := hmono (show j + 1 + 1 ≤ j + 1 + 1 + 1 by omega)
      omega
  · intro m j hmj hjk
    have hA : Antitone (rK F γ b) := antitone_nat_of_succ_le (hanti b)
    have hM : QPConstEx.aT (m + 1) ≤ QPConstEx.aT (j + 1) := hmono (by omega)
    refine ⟨?_, hA hmj⟩
    rw [hrKm, hrKm]
    have := hA hmj
    omega
  · intro j; exact le_refl _

theorem zoneArith_F3g {Crec : QRPC.ConstRec} (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) {d : ℕ}
    (hd : d ≤ 2000) :
    ZoneArith (QXFinal3.F3g Crec P q) γ (fun j => 617 * QPConstEx.aT (j + 1))
      (fun j => QUGSep.gk (QXFinal3.F3g Crec P q).par j) (fun j => d * QPConstEx.aT (j + 1)) :=
  zoneArith_of_aT _ γ rfl rfl rfl rfl (fun k => QULd.gk_parT k) hd

end QRLE
