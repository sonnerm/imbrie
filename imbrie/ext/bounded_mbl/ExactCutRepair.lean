import imbrie.ext.bounded_mbl.CutRowBudget
import imbrie.ext.bounded_mbl.SectorRowRepair

/-! # Exact physical hopping rows on a nonresonant initial box -/

open MBL MBL.Imbrie Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- The physical XX+YY bond has at most one nonzero entry per row. -/
theorem row_cut_hopping_rpow (J : ℝ) (c : Fin L) (s : Config L) (σ : ℝ) (hs : 0 < σ) :
    ∑ t, ‖cutBond J 0 c s t‖^σ ≤ (2*|J|)^σ := by
  by_cases endpt : c.val+1 < L
  · let d : Fin L := ⟨c.val+1,endpt⟩
    have ne : c ≠ d := by intro eq; have h := congrArg Fin.val eq; dsimp [d] at h; omega
    have zero (t : Config L) (ht : t ≠ s ∘ Equiv.swap c d) : cutBond J 0 c s t = 0 := by
      have hide : hop c d s t=0 := by by_contra nz; exact ht (hop_labels c d ne s t nz).2
      dsimp only [d] at hide
      simp only [cutBond,endpt,↓reduceDIte,Complex.ofReal_zero,zero_smul,add_zero,
        Matrix.smul_apply,smul_eq_mul,hide,mul_zero]
    rw [Finset.sum_eq_single (s ∘ Equiv.swap c d) (fun t _ ht => by simp [zero t ht,hs.ne']) (by simp)]
    exact Real.rpow_le_rpow (norm_nonneg _) ((entry_le_norm ..).trans (by simpa using norm_cutBond_le J 0 c)) hs.le
  · simp [cutBond,endpt,hs.ne']; positivity

theorem row_cut_hopping (J : ℝ) (c : Fin L) (s : Config L) :
    SectorRepair.row (cutBond J 0 c) s ≤ 2*|J| := by
  simpa [SectorRepair.row] using row_cut_hopping_rpow J c s 1 zero_lt_one

namespace SplitBox
variable (b : SplitBox L)

private def internalBond (J : ℝ) (c : Fin L) : Op L :=
  if h : c.val+1 < L then
    if (c ∈ b.left ↔ (⟨c.val+1,h⟩ : Fin L) ∈ b.left) then cutBond J 0 c else 0 else 0

private def internal (J : ℝ) : Op L := ∑ c, b.internalBond J c

private lemma internal_bounds (J : ℝ) :
    ‖b.internal J‖ ≤ L*(2*|J|) ∧ (∀ s, SectorRepair.row (b.internal J) s ≤ L*(2*|J|)) ∧
      ∀ s, SectorRepair.row (b.internal J)ᴴ s ≤ L*(2*|J|) := by
  have norm (c : Fin L) : ‖b.internalBond J c‖ ≤ 2*|J| := by
    unfold internalBond
    split_ifs
    · simpa using norm_cutBond_le J 0 c
    · simp
    · simp
  have row (c : Fin L) (s : Config L) : SectorRepair.row (b.internalBond J c) s ≤ 2*|J| := by
    unfold internalBond
    split_ifs
    · exact row_cut_hopping J c s
    · simp [SectorRepair.row]
    · simp [SectorRepair.row]
  have adj : (b.internal J)ᴴ = b.internal J := by
    unfold internal
    rw [conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro c _
    unfold internalBond
    split_ifs <;> first | exact (cutBond_isHermitian J 0 c).eq | exact conjTranspose_zero
  have rows (s) := (SectorRepair.row_sum_le (b.internalBond J) s).trans (Finset.sum_le_sum fun c _ => row c s)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at rows
  refine ⟨?_,rows,by rwa [adj]⟩
  exact (norm_sum_le ..).trans (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun c _ => norm c))

/-- The initial same-sector spacing test is local to the box and needs only
the bare independent fields. -/
theorem law_bad_bare_sector (Δ δ : ℝ) :
    law {ω | ¬ b.BareSectorSep Δ ω δ} ≤ ENNReal.ofReal (4^L * δ) := by
  classical
  let e (s : Config L) (ω : Disorder) := bareEnergy Δ ω b.offset L s
  let H (p : Config L × Config L) := {ω : Disorder | p.1 ≠ p.2 ∧ |e p.1 ω-e p.2 ω| < δ}
  have cover : {ω | ¬ b.BareSectorSep Δ ω δ} ⊆ ⋃ p, H p := by
    intro ω h
    change ¬ ∀ s t : Config L, b.charges s=b.charges t → s ≠ t → δ ≤ |e s ω-e t ω| at h
    push Not at h
    obtain ⟨s,t,_,ne,lt⟩ := h
    exact Set.mem_iUnion.mpr ⟨(s,t),ne,lt⟩
  have win (p : Config L × Config L) : law (H p) ≤ ENNReal.ofReal δ := by
    by_cases ne : p.1 = p.2
    · simp [H,ne]
    obtain ⟨i,hi⟩ : ∃ i, p.1 i ≠ p.2 i := Function.ne_iff.mp ne
    apply (measure_mono (t := {ω | |e p.1 ω-e p.2 ω - 0| ≤ δ}) ?_).trans
    · exact law_dressed_gap_of_endpoint_lipschitz (fun ω s => e s ω) (measurable_bareEnergy Δ b.offset)
        Δ b.offset i hi (fun _ _ _ _ _ => by simp [e]; positivity) 0 δ
    · intro ω h
      change |e p.1 ω-e p.2 ω-0| ≤ δ
      simpa only [sub_zero] using h.2.le
  apply (measure_mono cover).trans ((measure_iUnion_fintype_le law H).trans ?_)
  apply (Finset.sum_le_sum fun p _ => win p).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity : 0 ≤ (4:ℝ)^L)]
  congr 1
  simp [Config,show (4:ℝ) = 2*2 by norm_num,mul_pow,ENNReal.ofReal_pow]

/-- Uniformly over disorder in the passing box, one exact charge-preserving
basis matches all bare labels. The new hopping rows in that basis include
all targets where the bare crossing has zero matrix element. -/
theorem exact_repaired_rows (J Δ : ℝ) (ω : Disorder) (δ : ℝ)
    (sep : b.BareSectorSep Δ ω δ) (small : 2*(L*(2*|J|)) < δ) :
    let v : ℝ := L*(2*|J|)
    let a := v/(δ-2*v)
    ∃ (σ : Equiv.Perm (Config L)) (W : unitaryGroup (Config L) ℂ),
      (∀ s, b.charges (σ s) = b.charges s ∧ |b.energy J Δ ω (σ s)-bareEnergy Δ ω b.offset L s| ≤ v) ∧
      (∀ s t, b.charges s ≠ b.charges t → W.val s t=0) ∧
      inEigenbasis W (chargePinch b.left (boxHam J Δ ω b.offset L)) =
        diagonal (fun s => (b.energy J Δ ω (σ s):ℂ)) ∧
      ∀ (c : Fin L) (s : Config L) (T : Finset (Config L)),
        (∀ t ∈ T, cutBond J 0 c s t=0) →
        ∑ t ∈ T, ‖inEigenbasis W (cutBond J 0 c) s t‖ ≤ (2*a+a^2)*(2*|J|) := by
  intro v a
  have form : chargePinch b.left (boxHam J Δ ω b.offset L) =
      diagonal (fun s => (bareEnergy Δ ω b.offset L s : ℂ)) + b.internal J := by
    rw [chargePinch_boxHam,boxHam_zero_diagonal]; rfl
  obtain ⟨U,uq,exactU⟩ := b.energy_exact J Δ ω
  rw [form] at exactU
  obtain ⟨norm,rows,cols⟩ := b.internal_bounds J
  obtain ⟨σ,W,near,sector,diag,wr,wc⟩ := SectorRepair.repair b.charges U (b.internal J)
    (b.energy J Δ ω) (bareEnergy Δ ω b.offset L) uq exactU norm small rows cols sep
  refine ⟨σ,W,near,sector,by rw [form]; exact diag,?_⟩
  intro c s T hz
  exact SectorRepair.new_entries W (cutBond J 0 c) (show 0 ≤ a from
    div_nonneg (by dsimp [v]; positivity) (by linarith)) (by positivity) wr wc (row_cut_hopping J c) s T hz

end SplitBox
end BoundedMBL
