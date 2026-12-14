import imbrie.QAEncoderDirectPay
import imbrie.QAEncoderProtectedIteration

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
namespace QAAligned

variable {ρ : QPFRow.FormalRow} {x y : ρ.κ → ℝ}
local notation "T" => pair ρ x y

variable {e : CD.Key} {P : DisorderLaw} {ε : ℝ}
variable {S : Finset ρ.κ} {site : ρ.κ → ℤ}
local notation "d₀" => (fun c : ρ.κ => |x c - y c|)
local notation "φ₀" => (QFEgNeed.phiDist (L := ρ.L) site 100000)
local notation "rL" => (fun _ : ℕ => (150 : ℝ))
local notation "rH" => (fun _ : ℕ => (157 : ℝ))

theorem Setup.commit_loop (b : Setup ρ e P ε x y) (hs : Small P ε) {W : ℝ} (hW : 4 ≤ W) :
    QAProtected.Prices.CommitLoop T (inner ρ.L e) (QAGauge.postBox ρ.L e) ρ.clock W ε S φ₀ d₀ := by
  intro j hj hR E p
  have g := b.steps j hj hR
  have hok := ok b.rx b.ry
  have hw : 0 ≤ W := by linarith
  have hL (i : ℕ) : 1 ≤ QAGauge.Triangle.funds W i :=
    (show (1:ℝ) ≤ W/2 by linarith).trans (QAGauge.Triangle.fund_bounds hw i).1
  have hl (i : ℕ) := zero_le_one.trans (hL i)
  have hε := hs.pos
  have h1 := hs.one
  have hH (i : ℕ) : 1 ≤ QADual.reserve W ε i :=
    (show (1:ℝ) ≤ W by linarith).trans (QADual.reserve_ge hw hε h1 i)
  have hh (i : ℕ) := zero_le_one.trans (hH i)
  have ht := (QADual.toll_bounds j).1
  refine p.advance hok hj hR g ?_ ?_
  · have h0 : 0 ≤ QAProtected.Prices.LowAfter W j := add_nonneg (hl j) (by positivity)
    refine g.commit (A := QAGauge.Triangle.funds W) (u := rL) hok hj hε h1 (fun _ => abs_nonneg _)
      (by norm_num) h0 (hl _) (QADual.low_room hw j) p.low p.major ?_
    intro hm D M M' s m w h hg hD hM
    exact b.pay_rot (site := site) (S := S) (A := QAGauge.Triangle.funds W) (u := rL) (E := E) (M' := M')
      hs hj (fun i _ => hL _) (QAProtected.Prices.funds_mono hw) (by intros; norm_num)
      (fun _ _ _ => le_rfl) (by norm_num) hm h hg hD hM
  · have h0 : 0 ≤ QAProtected.Prices.HighAfter W ε j := div_nonneg (hh _) (by norm_num)
    refine g.commit (A := QADual.reserve W ε) (u := rH) hok hj hε h1 (fun _ => abs_nonneg _)
      (by norm_num) h0 (hh _) (QADual.high_room (hh _) j) p.high p.major ?_
    intro hm D M M' s m w h hg hD hM
    exact b.pay_rot (site := site) (S := S) (A := QADual.reserve W ε) (u := rH) (E := E) (M' := M')
      hs hj (fun i _ => hH _) (QADual.reserve_mono hw hε h1) (by intros; norm_num)
      (fun _ _ _ => le_rfl) (by norm_num) hm h hg hD hM

theorem Setup.window (b : Setup ρ e P ε x y) (hs : Small P ε) {W : ℝ} (hW : 4 ≤ W)
    (h0 : ∃ E, QAProtected.Prices.Prior T (inner ρ.L e) W ε S φ₀ d₀ 0 E)
    (hp : QAProtected.Prices.PassLoop T (inner ρ.L e) (QAGauge.postBox ρ.L e) ρ.clock W ε S φ₀ d₀) :
    QAGauge.WindowOutput T ρ.clock (inner ρ.L e) (QAGauge.postBox ρ.L e) W ε 150 S φ₀ d₀
      (QAGauge.rateLedger T (QAGauge.Triangle.funds W) rL ε φ₀) := by
  have hw : 0 ≤ W := by linarith
  have hn (i : ℕ) :=
    (div_nonneg hw (by norm_num : (0:ℝ) ≤ 2)).trans (QAGauge.Triangle.fund_bounds hw i).1
  constructor
  · obtain ⟨E,hE⟩ := h0
    refine ⟨E,QAGauge.Monitor.toObserve ?_⟩
    exact hE.low.transfer (hn 0) (QAGauge.Triangle.fund_bounds hw 0).2 hs.pos hs.one le_rfl
      (fun _ => abs_nonneg _) (fun _ _ => le_rfl)
  · intro j hj
    obtain ⟨_,e',ge⟩ := QAProtected.Prices.dual_loop h0 hp (b.commit_loop hs hW) hj
    have ht := (QADual.toll_bounds j).1
    have hl : QAProtected.Prices.LowAfter W j ≤ QAGauge.Triangle.funds W (j+1) :=
      (le_add_of_nonneg_right (mul_nonneg ht (hn _))).trans (QADual.low_room hw j)
    have h0 : 0 ≤ QAProtected.Prices.LowAfter W j := add_nonneg (hn j) (by positivity)
    refine ⟨e',QAGauge.Monitor.toObserve ?_⟩
    exact ge.low.transfer h0 (hl.trans (QAGauge.Triangle.fund_bounds hw _).2) hs.pos hs.one le_rfl
      (fun _ => abs_nonneg _) (fun _ _ => le_rfl)

end QAAligned
