import imbrie.QAEncoderDirectRotation
import imbrie.QAEncoderProtectedCharge

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX.RS
namespace QAAligned

variable {ρ : QPFRow.FormalRow} {x y : ρ.κ → ℝ} {j : ℕ}
local notation "T" => pair ρ x y

variable {e : CD.Key} {P : DisorderLaw} {ε : ℝ}

section
variable {L m : ℕ} {K D : Finset (Fin L)} {s : Fin L} {u : ℝ}
theorem guard_slope_row (hu : 0 ≤ u) (hu' : u ≤ 158) (hD : D.card ≤ 512 * m)
    (hi : PKOutputs.IsInterval D) (hs : s ∈ D) (hh : (K ∩ D).Nonempty)
    (hK : K.card ≤ 216 * m) (hk : PKOutputs.IsInterval K) (z : ℤ) :
    QAGauge.Triangle.FitsSlope u m (fun y => |(((y.val : ℤ) - z : ℤ) : ℝ)| / 100000) K s := by
  let ψ := fun y : Fin L => |(((y.val : ℤ) - z : ℤ) : ℝ)| / 100000
  have hn : K.Nonempty := hh.mono Finset.inter_subset_left
  obtain ⟨t,ht,he⟩ := Finset.exists_mem_eq_inf' hn ψ
  obtain ⟨q,hq⟩ := hh
  obtain ⟨hqk,hqd⟩ := Finset.mem_inter.mp hq
  have hv : |((s.val : ℤ) - (t.val : ℤ) : ℤ)| ≤ (728 : ℤ) * m := by
    have h₁ := PX.LR.span_le_card hi hs hqd
    have h₂ := PX.LR.span_le_card hi hqd hs
    have h₃ := PX.LR.span_le_card hk ht hqk
    have h₄ := PX.LR.span_le_card hk hqk ht
    apply abs_le.2
    constructor <;> omega
  have ht' : |(((s.val : ℤ) - (t.val : ℤ) : ℤ) : ℝ)| ≤ 728 * (m : ℝ) := by exact_mod_cast hv
  have hw : ψ s ≤ m + ψ t := by
    unfold ψ
    have hu0 := abs_sub_le (s.val : ℝ) (t.val : ℝ) z
    push_cast at ht' ⊢
    linarith only [hu0,ht',Nat.cast_nonneg m (α := ℝ)]
  change u * max (m : ℝ) (ψ s) ≤ 158 * m + u * max 0 (QRS4C.sFloor ψ K)
  rw [QRS4C.sFloor,dite_eq_left hn,he,mul_max_of_nonneg _ _ hu]
  apply max_le
  · exact (mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg hu (le_max_left ..)))
  refine (mul_le_mul_of_nonneg_left hw hu).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_right ..) hu)

end

structure Small (P : DisorderLaw) (ε : ℝ) : Prop where
  pos : 0 < ε
  one : ε ≤ 1
  scale : ε ≤ QPConstEx.δT
  pre : ε ≤ QPConstEx.ePre P.densityBound
  raw : 8 * (32*QPConstExCI.DsT)^2 * ε ≤ 1

variable {A u : ℕ → ℝ} {S : Finset ρ.κ} {site : ρ.κ → ℤ}
local notation "d₀" => (fun c : ρ.κ => |x c - y c|)
local notation "φ₀" => (QFEgNeed.phiDist (L := ρ.L) site 100000)
local notation "Λ₀" => QAGauge.rateLedger T A u ε φ₀
local notation "ZA" => QUNv.TwoRun.zA T j
local notation "ZB" => QUNv.TwoRun.zB T j
variable {D : Finset (Fin ρ.L)} {m : ℕ} {w : ℝ} {s : Fin ρ.L} {M M' : Op ρ.L}

theorem Setup.pay_contact (b : Setup ρ e P ε x y) (hε : Small P ε) (hj : j < ρ.clock)
    (hA : ∀ i ≤ j, 1 ≤ A (i+1)) (ha : Monotone A)
    (hu : ∀ i ≤ j, 93 ≤ u (i+1)) (hu' : Antitone u) (hup : u (j+1) ≤ 158)
    {E : I1RLDefs.LocIso (QUNear.UL ρ.L) ((T).zA j) ((T).zB j)}
    (hm : QAGauge.Monitor (QAGauge.postBox ρ.L e j) (A (j+1)) ε (u (j+1)) S φ₀ d₀ ((Λ₀).z j) E)
    (h : QAProtected.Prices.Shape D M s m) (hg : QPConstEx.aT (j+1) ≤ m) (hD : D ⊆ inner ρ.L e (j+1))
    (hM : ‖M‖ ≤ |w| * (T).W.P.Γ ^ m) (ν : I1OpStep.TIx ρ.L ((T).bs j))
    (hν : (clip ρ.L (I1VCompose.tS ν) ∩ D).Nonempty) :
    512 * (m:ℝ) * (2 * ‖M‖ * ‖((T).tB j ν.1).val - ((T).tA j ν.1).val‖) ≤
      QAGauge.pay (QAGauge.Triangle.toll j * A (j+1)) ε (u (j+1)) S φ₀ d₀ w m s := by
  have hh := hν.mono (Finset.inter_subset_inter (Finset.Subset.refl _) hD)
  have hmem := List.get_mem ((T).bs j) ν.1
  have ht := b.test j hj _ hmem (Finset.not_disjoint_iff_nonempty_inter.mpr hh)
  have hw := b.bound j hj _ hmem
  have hc := guard_inside hh hw
  have hsz : (clip ρ.L (I1VCompose.tS ν)).card ≤ 216 * m :=
    (QULk.card_clip_le _).trans (hw.trans (Nat.mul_le_mul_left _ hg))
  have hk : (clip ρ.L (I1OpStep.tB ν)).card ≤ 216 * m + 1 :=
    (Finset.card_le_card (clip_mono ((b.rx.hck j hj).BS _ (List.get_mem _ ν.1)))).trans
      (Nat.le_succ_of_le hsz)
  have hu0 : 0 ≤ u (j+1) := le_trans (by norm_num) (hu j le_rfl)
  have hW : 0 ≤ A (j+1) := zero_le_one.trans (hA j le_rfl)
  have hb := b.born hε.pos hε.one hε.raw hj ν hc hA ha hu hu' hm
  have hf := b.low _ ht
  have ht' := b.turn hj ν ht
  change ‖M‖ ≤ |w| * (QPFRow.W ρ x).P.Γ ^ m at hM
  rw [b.gamma] at hM
  exact QAProtected.Prices.guard_paid (j := j) (K := clip ρ.L (I1OpStep.tB ν))
    (D := clip ρ.L (I1VCompose.tS ν))
    (s := s) (S := S) (φ := φ₀) (dv := d₀) (w := w) (u := u (j+1)) hε.pos hε.scale hε.pre
    hg hk hW hf (fun _ => abs_nonneg _) (fun c _ => guard_slope_row hu0 hup h.size
      h.interval h.anchor hν hsz (QULk.clip_interval _) (site c)) hb ht' (norm_nonneg _)
    (norm_nonneg _) hM

theorem Setup.pay_rot (b : Setup ρ e P ε x y) (hε : Small P ε) (hj : j < ρ.clock)
    (hA : ∀ i ≤ j, 1 ≤ A (i+1)) (ha : Monotone A)
    (hu : ∀ i ≤ j, 93 ≤ u (i+1)) (hu' : Antitone u) (hup : u (j+1) ≤ 158)
    {E : I1RLDefs.LocIso (QUNear.UL ρ.L) ((T).zA j) ((T).zB j)}
    (hm : QAGauge.Monitor (QAGauge.postBox ρ.L e j) (A (j+1)) ε (u (j+1)) S φ₀ d₀ ((Λ₀).z j) E)
    (h : QAProtected.Prices.Shape D M s m) (hg : QPConstEx.aT (j+1) ≤ m) (hD : D ⊆ inner ρ.L e (j+1))
    (hM : ‖M‖ ≤ |w| * (T).W.P.Γ ^ m) :
    QAProtected.Prices.swung
      (QUO2aRun.stepDataT (I1WRun.WPar.P (QUNv.TwoRun.W T)) ZA (QUNv.TwoRun.reg T j) (QUNv.TwoRun.bs T j) (QUNv.TwoRun.tA T j)).Tall
      (QUO2aRun.stepDataT (I1WRun.WPar.P (QUNv.TwoRun.W' T)) ZB (QUNv.TwoRun.reg T j) (QUNv.TwoRun.bs T j) (QUNv.TwoRun.tB T j)).Tall M M' ≤ ‖M' - M‖ +
      QAGauge.pay (QAGauge.Triangle.toll j * A (j+1)) ε (u (j+1)) S φ₀ d₀ w m s := by
  have hi := QRRA.own_sep_loc_gen ρ x b.lx hj
  have hw := b.watch hj
  have hc (ν : I1OpStep.TIx ρ.L ((T).bs j)) : (I1OpStep.sPart ρ.L ((T).reg j)).cell
      (I1OpStep.sCell ((T).reg j) ((T).bs j) ν) = clip ρ.L (I1VCompose.tS ν) :=
    pair_cell b.rx hj y ν
  refine QAProtected.Prices.swing_paid (P := (T).W.P) (P' := (T).W'.P) (Z := ZA) (Z' := ZB)
    (M := M) (M' := M') (n := m) (δ := QAGauge.pay (QAGauge.Triangle.toll j * A (j+1)) ε (u (j+1)) S φ₀ d₀ w m s)
    ((T).reg j) ((T).bs j) ((T).tA j) ((T).tB j) h.supp
    (fun ν => by rw [hc ν]; exact hw.rotA ν) (fun ν => by rw [hc ν]; exact hw.rotB ν)
    (fun {ν ν'} => hi.cell_inj ν ν') h.size ((QPConstEx.aT_pos _).trans_le hg) ?_ ?_
  · have he := hε.pos
    have hW : 0 ≤ A (j+1) := zero_le_one.trans (hA j le_rfl)
    exact Finset.sum_nonneg fun c _ => mul_nonneg
      (QPS2.env_nonneg (by unfold QAGauge.Triangle.toll; positivity) he.le _ _ _ _) (abs_nonneg _)
  intro ν ht
  rw [hc ν] at ht
  exact b.pay_contact hε hj hA ha hu hu' hup hm h hg hD hM ν
    (Finset.not_disjoint_iff_nonempty_inter.mp ht)

end QAAligned
