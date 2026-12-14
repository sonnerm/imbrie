import imbrie.QAEncoderDirectCover
import imbrie.QAEncoderDirectTrack

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
namespace QAAligned

variable {ρ : QPFRow.FormalRow} {x y : ρ.κ → ℝ} {e : CD.Key}
  {S : Finset ρ.κ} {φ : ρ.κ → Fin ρ.L → ℝ} {βL βT βP : ρ.κ → ℝ}
  {Wc ε us : ℝ} {G : Finset (Fin ρ.L)} {l : ℝ}
local notation "t₀" => QAAligned.pair ρ x y
local notation "w₀" => QUNv.TwoRun.rA t₀ ρ.clock
local notation "w₁" => QUNv.TwoRun.rB t₀ ρ.clock
local notation "d₀" => (fun k : ρ.κ => |x k - y k|)

theorem direct_read {B : QAGauge.Track.Chosen t₀} {a : QAGauge.Track ((t₀).rA 0).Y}
    {Λ : QFEcFrz.TLedg t₀ ρ.κ}
    (hok : (t₀).OK ρ.clock)
    (hs : Steps t₀ ρ.clock (inner ρ.L e) (QAGauge.postBox ρ.L e))
    (hw : QAGauge.WindowOutput t₀ ρ.clock (inner ρ.L e) (QAGauge.postBox ρ.L e) Wc ε us S φ d₀ Λ)
    (hc : Controls t₀ ρ.clock B a) (hx : Sectors t₀ ρ.clock B G (QAGauge.afterZone ρ.L e))
    (hu : ∀ i ∉ G, (ρ.u (w₀).Y.st.plus) i = (ρ.u' (w₀).Y.st.plus) i)
    (hv : QAGauge.Track.Visible t₀ B a ρ.clock (ρ.u (w₀).Y.st.plus) (ρ.u' (w₀).Y.st.plus))
    (hA : ∀ E : I1RLDefs.LocIso (QUNear.UL ρ.L) ((t₀).rA 0).Y ((t₀).rB 0).Y,
      a.total E ≤ QPDRA2.rho S βL x y / 2)
    (hr : ∀ E : I1RLDefs.LocIso (QUNear.UL ρ.L) (w₀).Y (w₁).Y,
      ∑ i ∈ (QAGauge.Track.pre t₀ B a ρ.clock).rest, QFEgNeed.dRow (ρ := ρ) w₀ w₁ E i =
        l - a.signal (ρ.u (w₀).Y.st.plus) (ρ.u' (w₀).Y.st.plus))
    (ht : 2 * (∑ j ∈ Finset.range ρ.clock, QAGauge.Track.contactCost t₀ B G Wc ε us S φ d₀ j) ≤
      QPDRA2.rho S βT x y)
    (hp : ∀ E : I1RLDefs.LocIso (QUNear.UL ρ.L) (w₀).Y (w₁).Y,
      QAGauge.MotionOn (inner ρ.L e ρ.clock) Wc ε us S φ d₀ E →
      |∑ i ∈ QAGauge.posSet (w₀).Y, QFEgNeed.dRow (ρ := ρ) w₀ w₁ E i| ≤ QPDRA2.rho S βP x y)
    (hy : QPFRow.readG ρ w₁ = QPFRow.val ρ y) :
    |QPFRow.val ρ y - QPFRow.val ρ x - l| ≤
      QPDRA2.rho S (fun k => βL k + βT k + βP k) x y := by
  obtain ⟨E,hE,hT⟩ := QAAligned.contact_on hok hc hs hx (QAGauge.after_post e) (post_sub _ _)
    (next_sub _ _) hw hA
  have hmain := QAGauge.Track.PartialCost.read (ρ := ρ) (w := w₀) (w' := w₁) hT hu
  have heq := QAGauge.Track.read_all (ρ := ρ) (w := w₀) (w' := w₁)
    (QAGauge.Track.pre_nonPos hc.picked B ρ.clock) E
  rw [QAGauge.Track.pre_signal hv,mul_add,show ∀ r : ℝ, 2 * (r / 2) = r by intro r; ring] at hmain
  rw [hr E] at heq
  rw [QFEgNeed.rho_add ρ,QFEgNeed.rho_add ρ,← hy]
  change |QPFRow.readG ρ w₁ - QPFRow.readG ρ w₀ - l| ≤ _
  rw [heq,add_sub_right_comm,add_sub_assoc]
  rw [sub_right_comm,sub_self,zero_sub,← sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add (hmain.trans (add_le_add le_rfl ht)) (hp E hE))

end QAAligned
