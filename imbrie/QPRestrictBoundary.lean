import imbrie.QPRestrict
import imbrie.LLAStepBoundary
import imbrie.LLAStepFrame

/-! # QPRestrictBoundary (package CI1): the fixed-plus boundary corollary (CP2-I (16)–(17); MR T6)

For `I : Interval L n` (the window `J`), the box Hamiltonian `boxHam γ ω o L` (fixed plus spins at
the ends of the box) and the window Hamiltonian `boxHam γ ω (o + I.start) n` (fixed plus spins at
the ends of the window, embedded by `LLAStep.embed`), generators `Gens A a m μ`, `S = ∑ a j`,
`2S + ν ≤ μ`, `ν > 0`, integer `b ≥ 2`, unit disorder:

  `E_J[F H_Λ F*] − FJ H_J FJ* = c·1 + B_∂ + E_∂`,
  `B_∂` Hermitian, supported in `strip I b` (width `b` at the artificial cuts),
  `‖E_∂‖ ≤ max(1,|γ|)(64(b+1) + 32/(1−e^{−ν})) e^{4S} e^{−ν⌊b/2⌋}`
          `≤ 128 max(1,|γ|)(b+1) e^{4S} e^{−ν⌊b/2⌋}` when `ν ≥ 1`;
  `c = B_∂ = E_∂ = 0` when the window is the box.

`boundary_fwd` (orientation `F O F*`, the run's), `boundary_heis` (orientation `F* O F`).
`frame_fwd`: `FJ (embed O) FJ* = embed (V O V*)` for a unitary `V` of the window.

The proof is that of `LLAStep.boundaryComparison` (node decomposition, near/far terms, the cut
charges, the shell sum), with the restriction estimate replaced by the sharp `restrict_heis`:
this removes the prefactor `e^{2μ}` of `LLAStep.BoundaryComparison` (the price of a term on two
sites is now `e^{4S}e^{−νd}` instead of `e^{2μ−νd}`). -/

open Matrix MBL MFI NormedSpace
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace QPRestrict

open BoundedMBL (Interaction frameProduct)
open ImbrieModel ImbrieModel.LLAStep ImbrieModel.LLAStep.Boundary ImbrieModel.IntervalAverage
open ImbrieModel.FrozenSector (Interval)

namespace Bd

variable {L n : ℕ} {κ : ℕ → Type} [∀ j, Fintype (κ j)]
variable (A : (j : ℕ) → Interaction L (κ j))
variable {a : ℕ → ℝ} {m d : ℕ} {μ : ℝ} {Q R : Finset (Fin L)} {O : Op L}

/-- The sharp price of one term (`restrict_heis`). -/
def sprice (a : ℕ → ℝ) (m : ℕ) (μ : ℝ) (R : Finset (Fin L)) (d : ℕ) (O : Op L) : ℝ :=
  ‖O‖ * (Real.exp (2 * (∑ j ∈ Finset.range m, a j) * R.card) - 1) *
    Real.exp (-(μ - 2 * ∑ j ∈ Finset.range m, a j) * d)

theorem compare (h : Gens A a m μ) (room : 2 * ∑ j ∈ Finset.range m, a j ≤ μ)
    (hr : IsInterval R) (hq : R ⊆ Q) (ho : SupportedOn R O) (hd : Far R Q d) :
    ‖heis A m O - heis (restrictFamily A Q) m O‖ ≤ sprice a m μ R d O :=
  restrict_heis h room hr hq ho hd

theorem farInside (h : Gens A a m μ) (room : 2 * ∑ j ∈ Finset.range m, a j ≤ μ)
    (hr : IsInterval R) (hq : R ⊆ Q) (ho : SupportedOn R O) (hd : Far R Q d) :
    ‖localize Q (heis A m O) - heis (restrictFamily A Q) m O‖ ≤ sprice a m μ R d O := by
  have hs := supportedOnHeisRestrict L κ A m Q O (fun j hj => ho j (fun hjr => hj (hq hjr)))
  exact (localize_eq_of_supported hs) ▸ (localize_distance Q _ _).trans
    (compare A h room hr hq ho hd)

theorem farOutside (h : Gens A a m μ) (room : 2 * ∑ j ∈ Finset.range m, a j ≤ μ)
    (hr : IsInterval R) (hq : R ⊆ Qᶜ) (ho : SupportedOn R O) (hd : Far R Qᶜ d) :
    ∃ z : ℂ, ‖localize Q (heis A m O) - z • 1‖ ≤ sprice a m μ R d O := by
  have hs := supportedOnHeisRestrict L κ A m Qᶜ O (fun j hj => ho j (fun hjr => hj (hq hjr)))
  refine ⟨normTrace (heis (restrictFamily A Qᶜ) m O), ?_⟩
  rw [← localize_eq_scalar hs]
  exact (localize_distance Q _ _).trans (compare A h room hr hq ho hd)

theorem nearTerm (h : Gens A a m μ) (room : 2 * ∑ j ∈ Finset.range m, a j ≤ μ)
    (Y : Finset (Fin L)) (hr : IsInterval R) (hy : R ⊆ Y) (ho : SupportedOn R O)
    (hd : Far R Y d) :
    ∃ Z, SupportedOn (Q ∩ Y) Z ∧ ‖localize Q (heis A m O) - Z‖ ≤ sprice a m μ R d O := by
  let X := heis (restrictFamily A Y) m O
  have hs : SupportedOn Y X := supportedOnHeisRestrict L κ A m Y O
    (fun j hj => ho j (fun hjr => hj (hy hjr)))
  refine ⟨localize Q X, ?_, (localize_distance Q _ _).trans (compare A h room hr hy ho hd)⟩
  have e : localize (Q ∩ Y) X = localize Q X := by
    rw [← localize_localize Q Y X, localize_eq_of_supported hs]
  exact e ▸ supportedOn_localize (Q ∩ Y) X

theorem near_difference (h : Gens A a m μ) (room : 2 * ∑ j ∈ Finset.range m, a j ≤ μ)
    {S Y : Finset (Fin L)} (hy : Q ∩ Y ⊆ S)
    (hr : IsInterval R) (hry : R ⊆ Y) (ho : SupportedOn R O) (hd : Far R Y d) :
    ‖residue S (difference A Q m O)‖ ≤ 4 * sprice a m μ R d O := by
  obtain ⟨Z, hz, he⟩ := nearTerm (Q := Q) A h room Y hr hry ho hd
  obtain ⟨Z', hz', he'⟩ := nearTerm (Q := Q) (restrictFamily A Q) (h.restrict Q) room Y hr hry
    ho hd
  apply (residue_bound (MFI.SupportedOn.mono (MFI.SupportedOn.sub hz hz') hy) _).trans
  change 2 * ‖localize Q (heis A m O) - heis _ m (localize Q O) - (Z - Z')‖ ≤ _
  rw [heis_average]
  have eq : localize Q (heis A m O) - localize Q (heis (restrictFamily A Q) m O) - (Z-Z') =
      (localize Q (heis A m O)-Z) - (localize Q (heis (restrictFamily A Q) m O)-Z') := by abel
  rw [eq]
  linarith [norm_sub_le (localize Q (heis A m O)-Z) (localize Q (heis (restrictFamily A Q) m O)-Z')]

theorem far_difference (h : Gens A a m μ) (room : 2 * ∑ j ∈ Finset.range m, a j ≤ μ)
    {S : Finset (Fin L)} (hr : IsInterval R)
    (ho : SupportedOn R O) (side : (R ⊆ Q ∧ Far R Q d) ∨ (R ⊆ Qᶜ ∧ Far R Qᶜ d)) :
    ‖residue S (difference A Q m O)‖ ≤ 2 * sprice a m μ R d O := by
  rcases side with ⟨hi,hd⟩ | ⟨hi,hd⟩
  · apply (residue_bound (supportedOn_zero S) _).trans
    change 2 * ‖localize Q (heis A m O) - heis _ m (localize Q O) - 0‖ ≤ _
    rw [sub_zero, localize_eq_of_supported (MFI.SupportedOn.mono ho hi)]
    linarith [farInside A h room hr hi ho hd]
  · obtain ⟨z, hz⟩ := farOutside A h room hr hi ho hd
    apply (residue_bound (MFI.SupportedOn.sub (scalar_support S z)
      (scalar_support S (normTrace O))) _).trans
    change 2 * ‖localize Q (heis A m O) - heis _ m (localize Q O) - _‖ ≤ _
    rw [localize_eq_scalar (MFI.SupportedOn.mono ho hi), heis_smul_one]
    have eq : localize Q (heis A m O) - normTrace O • 1 - (z • 1 - normTrace O • 1) =
        localize Q (heis A m O) - z • 1 := by abel
    rw [eq]
    linarith

/-- The sharp price of a term on at most two sites, in the unit `unitPrice γ (2S) ν d`
`= max(1,|γ|) e^{4S − νd}`. -/
theorem sprice_bound (h : Gens A a m μ) {ν γ p : ℝ}
    (room : 2 * (∑ j ∈ Finset.range m, a j) + ν ≤ μ)
    (hc : R.card ≤ 2) (ho : ‖O‖ ≤ p * max 1 |γ|) :
    sprice a m μ R d O ≤ p * unitPrice γ (2 * ∑ j ∈ Finset.range m, a j) ν d := by
  set S := ∑ j ∈ Finset.range m, a j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j hj => h.nonneg j (Finset.mem_range.mp hj)
  have hcard : (R.card : ℝ) ≤ 2 := by exact_mod_cast hc
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have h1 : Real.exp (2 * S * R.card) - 1 ≤ Real.exp (2 * (2 * S)) := by
    have : Real.exp (2 * S * R.card) ≤ Real.exp (2 * (2 * S)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have h2 : Real.exp (-(μ - 2 * S) * d) ≤ Real.exp (-ν * d) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h0 : 0 ≤ Real.exp (2 * S * R.card) - 1 := by
    have := Real.one_le_exp (show 0 ≤ 2 * S * R.card by positivity); linarith
  unfold sprice unitPrice
  calc ‖O‖ * (Real.exp (2 * S * R.card) - 1) * Real.exp (-(μ - 2 * S) * d)
      ≤ (p * max 1 |γ|) * Real.exp (2 * (2 * S)) * Real.exp (-ν * d) := by
        have hp0 : 0 ≤ p * max 1 |γ| := (norm_nonneg _).trans ho
        exact mul_le_mul (mul_le_mul ho h1 h0 hp0) h2 (Real.exp_pos _).le
          (mul_nonneg hp0 (Real.exp_pos _).le)
    _ = p * (max 1 |γ| * Real.exp (2 * (2 * S) - ν * d)) := by
        rw [sub_eq_add_neg, Real.exp_add, show -(ν * d) = -ν * d by ring]; ring

theorem node_residue (I : Interval L n) (b k : ℕ) (hb : 2 ≤ b) (hf : ¬ (I.start = 0 ∧ n = L))
    (γ : ℝ) (ω : Disorder) (o : ℤ)
    (hw : ∀ x, |field ω x| ≤ 1 ∧ |transverse ω x| ≤ 1 ∧ |bond ω x| ≤ 1)
    (h : Gens A a m μ) {ν : ℝ} (hv : 0 < ν) (room : 2 * (∑ j ∈ Finset.range m, a j) + ν ≤ μ) :
    ‖residue (strip I b) (difference A (sites I) m (node γ ω o L k))‖ ≤
      if cutDistance I k ≤ b/2 then 12 * unitPrice γ (2 * ∑ j ∈ Finset.range m, a j) ν (b/2)
      else 6 * unitPrice γ (2 * ∑ j ∈ Finset.range m, a j) ν (cutDistance I k) := by
  have room' : 2 * ∑ j ∈ Finset.range m, a j ≤ μ := by linarith
  have hp (d : ℕ) := sprice_bound (d := d) A h room (root_card L k) (node_norm γ ω o L k hw)
  split
  · rename_i hk
    have hy := root_neighbourhood (L := L) k (b/2) (by omega)
    have hs := near_strip I b k ((closest_cut I k hf).imp
      (fun p => ⟨p.1,p.2.le.trans hk⟩) (fun p => ⟨p.1,p.2.le.trans hk⟩))
    have hh := near_difference A h room' hs (root_interval L k) hy.1 (node_support γ ω o L k) hy.2
    linarith [hp (b/2)]
  · rename_i hk
    have hh := far_difference (S := strip I b) A h room' (root_interval L k)
      (node_support γ ω o L k) (far_side I k (by omega))
    linarith [hp (cutDistance I k)]

theorem cut_residue (I : Interval L n) (b k : ℕ) (hb : 2 ≤ b) (i : Fin L)
    (hi : i ∈ sites I) (hk : i ∈ rootSites L k)
    (hs : sites I ∩ neighbourhood L k (b/2) ⊆ strip I b)
    (c γ : ℝ) (hc : |c| ≤ 1) (h : Gens A a m μ) {ν : ℝ} (hv : 0 < ν)
    (room : 2 * (∑ j ∈ Finset.range m, a j) + ν ≤ μ) :
    ‖residue (strip I b) (heis (restrictFamily A (sites I)) m ((c : ℂ) • siteOp i (pauli 2)))‖ ≤
      2 * unitPrice γ (2 * ∑ j ∈ Finset.range m, a j) ν (b/2) := by
  have room' : 2 * ∑ j ∈ Finset.range m, a j ≤ μ := by linarith
  let O : Op L := (c : ℂ) • siteOp i (pauli 2)
  have hO {R : Finset (Fin L)} (hi : i ∈ R) : SupportedOn R O :=
    fun j hj P => ((supportedOn_siteOp hi _) j hj P).smul_right _
  have hy := root_neighbourhood (L := L) k (b/2) (by omega)
  obtain ⟨Z, hZ, hE⟩ := nearTerm (Q := sites I) (restrictFamily A (sites I))
    (h.restrict (sites I)) room' (neighbourhood L k (b/2)) (root_interval L k) hy.1 (hO hk) hy.2
  rw [localize_eq_of_supported (supportedOnHeisRestrict L κ A m (sites I) O (hO hi))] at hE
  have hnorm : ‖O‖ ≤ 1 * max 1 |γ| := by
    rw [one_mul]
    exact (show ‖O‖ ≤ 1 by
      rw [show ‖O‖ = |c| * ‖siteOp i (pauli 2)‖ by simp [O, norm_smul]]
      exact product_le_one hc (norm_nonneg _) (norm_siteOp_pauli_two_le _)).trans (le_max_left ..)
  have hh := sprice_bound (d := b/2) (restrictFamily A (sites I)) (h.restrict (sites I)) room
    (root_card L k) hnorm
  exact (residue_bound (MFI.SupportedOn.mono hZ hs) _).trans (by linarith)

theorem charges_bound (I : Interval L n) (hn : 0 < n) (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (ω : Disorder) (o : ℤ) (hw : ∀ x, |bond ω x| ≤ 1) (h : Gens A a m μ) {ν : ℝ} (hv : 0 < ν)
    (room : 2 * (∑ j ∈ Finset.range m, a j) + ν ≤ μ) :
    let F := (residue (strip I b)).comp (flow (restrictFamily A (sites I)) m)
    ‖F (leftCharge I hn ω o) + F (rightCharge I hn ω o)‖ ≤
      4 * unitPrice γ (2 * ∑ j ∈ Finset.range m, a j) ν (b/2) := by
  intro F
  have hp : 0 ≤ unitPrice γ (2 * ∑ j ∈ Finset.range m, a j) ν (b/2) := by
    unfold unitPrice; positivity
  have hl : ‖F (leftCharge I hn ω o)‖ ≤ 2 * unitPrice γ (2 * ∑ j ∈ Finset.range m, a j) ν (b/2) := by
    unfold leftCharge
    split
    · rename_i hl
      apply cut_residue A I b I.start hb _ (site_mem_sites ..) _ _ _ _ (hw _) h hv room
      · simp [rootSites, Interval.site]
      · apply near_strip; left; simp [hl, Nat.dist]
    · rw [map_zero, norm_zero]; linarith
  have hr : ‖F (rightCharge I hn ω o)‖ ≤ 2 * unitPrice γ (2 * ∑ j ∈ Finset.range m, a j) ν (b/2) := by
    unfold rightCharge
    split
    · rename_i hr
      apply cut_residue A I b (I.start+n) hb _ (site_mem_sites ..) _ _ _ _ (hw _) h hv room
      · simp [rootSites, Interval.site]; omega
      · apply near_strip; right; simp [hr, Nat.dist]
    · rw [map_zero, norm_zero]; linarith
  exact (norm_add_le _ _).trans (by linarith)

/-- The shell inventory of `LLAStep.Boundary.ShellInventory` with the sharp unit price
`unitPrice γ (2S) ν`. -/
theorem inventory (I : Interval L n) (γ : ℝ) (ω : Disorder) (o : ℤ) {ν : ℝ} {b : ℕ}
    (hn : 0 < n) (_hm : 0 < m) (_narrow : strip I b ≠ sites I) (hb : 2 ≤ b) (hv : 0 < ν)
    (hw : ∀ x, |field ω x| ≤ 1 ∧ |transverse ω x| ≤ 1 ∧ |bond ω x| ≤ 1)
    (h : Gens A a m μ) (room : 2 * (∑ j ∈ Finset.range m, a j) + ν ≤ μ) :
    ∃ (N : ℕ) (B X : Op L) (Y : ℕ → Op L),
      SupportedOn (strip I b) B ∧ B.IsHermitian ∧
      defect A I γ ω o m = B + (X + ∑ k ∈ Finset.range N, Y k) ∧
      ‖X‖ ≤ 64 * ((b : ℝ) + 1) * unitPrice γ (2 * ∑ j ∈ Finset.range m, a j) ν (b/2) ∧
      ∀ k < N, ‖Y k‖ ≤
        32 * unitPrice γ (2 * ∑ j ∈ Finset.range m, a j) ν (b/2) * Real.exp (-ν) ^ k := by
  let S := strip I b
  let Q := sites I
  let D := defect A I γ ω o m
  set T := 2 * ∑ j ∈ Finset.range m, a j with hT
  let p := unitPrice γ T ν (b/2)
  have hp : 0 ≤ p := by dsimp [p, unitPrice]; positivity
  by_cases hf : I.start = 0 ∧ n = L
  · obtain ⟨h₀,rfl⟩ := hf
    refine ⟨0,0,0,fun _ => 0,supportedOn_zero _, Matrix.isHermitian_zero, ?_, ?_, by omega⟩
    · simp [full_defect A I h₀]
    · rw [norm_zero]; positivity
  let V (k : ℕ) := residue S (difference A Q m (node γ ω o L k))
  let F := (residue S).comp (flow (restrictFamily A Q) m)
  let C := F (leftCharge I hn ω o) + F (rightCharge I hn ω o)
  have hcut : localize Q (boxHam γ ω o L) + leftCharge I hn ω o + rightCharge I hn ω o =
      embed I (boxHam γ ω (o + (I.start : ℤ)) n) := cutIdentity L n I hn γ ω o
  have hd : residue S D = (∑ k ∈ Finset.range (L+1), V k) - C := by
    let G := (residue S).comp (difference A Q m)
    have hn' := congrArg G (node_sum γ ω o L)
    rw [map_sum] at hn'
    change residue S (localize Q (heis A m (boxHam γ ω o L)) -
      flow (restrictFamily A Q) m (embed I (boxHam γ ω (o + (I.start : ℤ)) n))) = _
    rw [← hcut, map_add, map_add, map_sub, map_add, map_add]
    change _ = (∑ k ∈ Finset.range (L+1), G (node γ ω o L k)) - _
    rw [← hn']
    change _ = residue S (localize Q (heis A m (boxHam γ ω o L)) -
      flow (restrictFamily A Q) m (localize Q (boxHam γ ω o L))) -
      (residue S (flow (restrictFamily A Q) m (leftCharge I hn ω o)) +
       residue S (flow (restrictFamily A Q) m (rightCharge I hn ω o)))
    rw [map_sub]
    abel
  have hV (k : ℕ) (_hk : k ∈ Finset.range (L+1)) : ‖V k‖ ≤
      if cutDistance I k ≤ b/2 then 12*p else 6*p*Real.exp (-ν)^(cutDistance I k-b/2) := by
    have hh := node_residue A I b k hb hf γ ω o hw h hv room
    by_cases hd : cutDistance I k ≤ b/2
    · simpa [hd, V, p, S, Q, T] using hh
    · simpa [hd, V, p, S, Q, T, shifted_price γ T ν (Nat.le_of_not_ge hd), mul_assoc] using hh
  obtain ⟨N,X,Y,he,hx,hy⟩ := bundle I b hf V C p (Real.exp (-ν)) hp (Real.exp_pos _).le
    (charges_bound A I hn b hb γ ω o (fun x => (hw x).2.2) h hv room) hV
  refine ⟨N,localize S D,X,Y,supportedOn_localize S D,?_,?_,hx,hy⟩
  · change star (localize S D) = _
    rw [← localize_star, (hermitian_defect A I γ ω o m h.skew).star_eq]
  · have eq := hd.trans he
    change D - localize S D = _ at eq
    change D = localize S D + _
    rw [← eq]
    abel

end Bd

open Bd in
/-- **Boundary corollary** (CP2-I (16)–(17)), Heisenberg orientation `F* O F`. -/
theorem boundary_heis {L n : ℕ} (I : Interval L n) (γ : ℝ) (ω : Disorder) (o : ℤ)
    {κ : ℕ → Type} [∀ j, Fintype (κ j)] {A : (j : ℕ) → Interaction L (κ j)}
    {a : ℕ → ℝ} {m : ℕ} {μ ν : ℝ} {b : ℕ} (hb : 2 ≤ b) (hv : 0 < ν)
    (hw : ∀ x : ℤ, |field ω x| ≤ 1 ∧ |transverse ω x| ≤ 1 ∧ |bond ω x| ≤ 1)
    (h : Gens A a m μ) (room : 2 * (∑ j ∈ Finset.range m, a j) + ν ≤ μ) :
    ∃ (c : ℝ) (B E : Op L),
      SupportedOn (strip I b) B ∧ B.IsHermitian ∧ E.IsHermitian ∧
      localize (sites I) (heis A m (boxHam γ ω o L))
          - heis (restrictFamily A (sites I)) m (embed I (boxHam γ ω (o + (I.start : ℤ)) n))
        = (c : ℂ) • (1 : Op L) + B + E ∧
      ‖E‖ ≤ max 1 |γ| * (64 * ((b : ℝ) + 1) + 32 / (1 - Real.exp (-ν)))
              * Real.exp (4 * (∑ j ∈ Finset.range m, a j) - ν * ((b / 2 : ℕ) : ℝ)) ∧
      (I.start = 0 → n = L → c = 0 ∧ B = 0 ∧ E = 0) := by
  have hden : 0 < 1 - Real.exp (-ν) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  set T := 2 * ∑ j ∈ Finset.range m, a j with hT
  have hp : 0 ≤ unitPrice γ T ν (b/2) :=
    mul_nonneg (le_max_of_le_left (by norm_num)) (Real.exp_pos _).le
  have h4 : 4 * (∑ j ∈ Finset.range m, a j) = 2 * T := by rw [hT]; ring
  rw [h4]
  by_cases full : I.start = 0 ∧ n = L
  · obtain ⟨hz, rfl⟩ := full
    refine ⟨0, 0, 0, supportedOn_zero _, Matrix.isHermitian_zero, Matrix.isHermitian_zero, ?_, ?_,
      fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    · simpa [defect] using full_defect A I hz γ ω o m
    · rw [norm_zero]; positivity
  by_cases hlocal : SupportedOn (strip I b) (defect A I γ ω o m)
  · refine ⟨0, defect A I γ ω o m, 0, hlocal, hermitian_defect A I γ ω o m h.skew,
      Matrix.isHermitian_zero, by simp [defect], ?_, fun h₀ hn => (full ⟨h₀, hn⟩).elim⟩
    rw [norm_zero]
    positivity
  have narrow : strip I b ≠ sites I := fun eq =>
    hlocal (eq.symm ▸ defect_support A I γ ω o m)
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn => by subst n; exact narrow (empty_strip I b)
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm => by
    subst m
    exact hlocal (zeroStep_support A I hn γ ω o b (by omega))
  obtain ⟨N, B, X, Y, hB, hherm, heq, hx, hy⟩ :=
    Bd.inventory A I γ ω o hn hm narrow hb hv hw h room
  refine ⟨0, B, defect A I γ ω o m - B, hB, hherm, (hermitian_defect A I γ ω o m h.skew).sub hherm,
    ?_, ?_, fun h₀ hn => (full ⟨h₀, hn⟩).elim⟩
  · change defect A I γ ω o m = _
    simp
  · rw [heq, add_sub_cancel_left]
    apply (shells_sum (by positivity) hv hx hy).trans_eq
    unfold unitPrice
    ring

/-- The constant of (17): for `ν ≥ 1`, `64(b+1) + 32/(1−e^{−ν}) ≤ 128(b+1)`. -/
theorem const_le {γ ν T : ℝ} {b t : ℕ} (hv : 1 ≤ ν) :
    max 1 |γ| * (64 * ((b : ℝ) + 1) + 32 / (1 - Real.exp (-ν))) * Real.exp (T - ν * t) ≤
      128 * max 1 |γ| * ((b : ℝ) + 1) * Real.exp T * Real.exp (-ν * t) := by
  have he : Real.exp (-ν) < 1 / 2 := by
    have h1 : Real.exp (-ν) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
    have h3 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]; rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    linarith
  have hden : 1 / 2 < 1 - Real.exp (-ν) := by linarith
  have hq : 32 / (1 - Real.exp (-ν)) ≤ 64 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hm : 0 < max 1 |γ| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hE : Real.exp (T - ν * t) = Real.exp T * Real.exp (-ν * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hE]
  have hx : 0 ≤ Real.exp T * Real.exp (-ν * t) := by positivity
  calc max 1 |γ| * (64 * ((b : ℝ) + 1) + 32 / (1 - Real.exp (-ν))) *
        (Real.exp T * Real.exp (-ν * t))
      ≤ max 1 |γ| * (128 * ((b : ℝ) + 1)) * (Real.exp T * Real.exp (-ν * t)) := by
        gcongr; linarith
    _ = _ := by ring

/-- **Boundary corollary, forward orientation** `F O F*` (the run's `U H U*`; CP2-I (16)–(17),
MR T6). `F = frameProduct U m`, `FJ = frameProduct UJ m`, `UJ j = exp (restrictTo (A j) J).total`. -/
theorem boundary_fwd {L n : ℕ} (I : Interval L n) (γ : ℝ) (ω : Disorder) (o : ℤ)
    {κ : ℕ → Type} [∀ j, Fintype (κ j)] {A : (j : ℕ) → Interaction L (κ j)}
    {a : ℕ → ℝ} {m : ℕ} {μ ν : ℝ} {b : ℕ} (hb : 2 ≤ b) (hv : 0 < ν)
    (hw : ∀ x : ℤ, |field ω x| ≤ 1 ∧ |transverse ω x| ≤ 1 ∧ |bond ω x| ≤ 1)
    (h : Gens A a m μ) (room : 2 * (∑ j ∈ Finset.range m, a j) + ν ≤ μ)
    (U UJ : ℕ → unitaryGroup (Config L) ℂ)
    (frame : ∀ j < m, (U j : Op L) = exp (A j).total)
    (frameJ : ∀ j < m, (UJ j : Op L) = exp (restrictTo (A j) (sites I)).total) :
    ∃ (c : ℝ) (B E : Op L),
      SupportedOn (strip I b) B ∧ B.IsHermitian ∧ E.IsHermitian ∧
      localize (sites I) ((frameProduct U m : Op L) * boxHam γ ω o L *
            star (frameProduct U m : Op L))
          - (frameProduct UJ m : Op L) * embed I (boxHam γ ω (o + (I.start : ℤ)) n) *
            star (frameProduct UJ m : Op L)
        = (c : ℂ) • (1 : Op L) + B + E ∧
      ‖E‖ ≤ max 1 |γ| * (64 * ((b : ℝ) + 1) + 32 / (1 - Real.exp (-ν)))
              * Real.exp (4 * (∑ j ∈ Finset.range m, a j) - ν * ((b / 2 : ℕ) : ℝ)) ∧
      (I.start = 0 → n = L → c = 0 ∧ B = 0 ∧ E = 0) := by
  have room' : 2 * (∑ j ∈ Finset.range m, (fun j => a (m - 1 - j)) j) + ν ≤ μ := by
    simp only [sum_rev]; exact room
  have hr := boundary_heis I γ ω o hb hv hw h.reverse room'
  simp only [sum_rev] at hr
  rw [restrictFamily_rev, heis_rev A U m frame,
    heis_rev (restrictFamily A (sites I)) UJ m frameJ] at hr
  exact hr

/-- (16)–(17) with the constant `128`, forward orientation, `ν ≥ 1`:
`‖E_∂‖ ≤ 128 max(1,|γ|)(b+1) e^{4S} e^{−ν⌊b/2⌋}`. -/
theorem boundary_fwd_128 {L n : ℕ} (I : Interval L n) (γ : ℝ) (ω : Disorder) (o : ℤ)
    {κ : ℕ → Type} [∀ j, Fintype (κ j)] {A : (j : ℕ) → Interaction L (κ j)}
    {a : ℕ → ℝ} {m : ℕ} {μ ν : ℝ} {b : ℕ} (hb : 2 ≤ b) (hv : 1 ≤ ν)
    (hw : ∀ x : ℤ, |field ω x| ≤ 1 ∧ |transverse ω x| ≤ 1 ∧ |bond ω x| ≤ 1)
    (h : Gens A a m μ) (room : 2 * (∑ j ∈ Finset.range m, a j) + ν ≤ μ)
    (U UJ : ℕ → unitaryGroup (Config L) ℂ)
    (frame : ∀ j < m, (U j : Op L) = exp (A j).total)
    (frameJ : ∀ j < m, (UJ j : Op L) = exp (restrictTo (A j) (sites I)).total) :
    ∃ (c : ℝ) (B E : Op L),
      SupportedOn (strip I b) B ∧ B.IsHermitian ∧ E.IsHermitian ∧
      localize (sites I) ((frameProduct U m : Op L) * boxHam γ ω o L *
            star (frameProduct U m : Op L))
          - (frameProduct UJ m : Op L) * embed I (boxHam γ ω (o + (I.start : ℤ)) n) *
            star (frameProduct UJ m : Op L)
        = (c : ℂ) • (1 : Op L) + B + E ∧
      ‖E‖ ≤ 128 * max 1 |γ| * ((b : ℝ) + 1) * Real.exp (4 * ∑ j ∈ Finset.range m, a j)
              * Real.exp (-ν * ((b / 2 : ℕ) : ℝ)) ∧
      (I.start = 0 → n = L → c = 0 ∧ B = 0 ∧ E = 0) := by
  obtain ⟨c, B, E, h1, h2, h3, h4, h5, h6⟩ :=
    boundary_fwd I γ ω o hb (by linarith) hw h room U UJ frame frameJ
  exact ⟨c, B, E, h1, h2, h3, h4, h5.trans (const_le hv), h6⟩

/-- The restricted forward conjugation acts inside the window: `FJ (embed O) FJ* = embed (V O V*)`
for a unitary `V` of the window (so `FJ H_J FJ*` is the window Hamiltonian in a unitary frame of
`Op n`; MR §6.3 step 1). -/
theorem frame_fwd {L n : ℕ} (I : Interval L n)
    {κ : ℕ → Type} [∀ j, Fintype (κ j)] {A : (j : ℕ) → Interaction L (κ j)}
    {a : ℕ → ℝ} {m : ℕ} {μ : ℝ} (h : Gens A a m μ)
    (UJ : ℕ → unitaryGroup (Config L) ℂ)
    (frameJ : ∀ j < m, (UJ j : Op L) = exp (restrictTo (A j) (sites I)).total) :
    ∃ V : unitaryGroup (Config n) ℂ, ∀ O : Op n,
      (frameProduct UJ m : Op L) * embed I O * star (frameProduct UJ m : Op L) =
        embed I ((V : Op n) * O * star (V : Op n)) := by
  obtain ⟨V, hV⟩ := existsIntervalFrame L n I _ (rev A m) m h.reverse.skew
  refine ⟨star V, fun O => ?_⟩
  have e := hV O
  rw [restrictFamily_rev, heis_rev (restrictFamily A (sites I)) UJ m frameJ] at e
  rw [e, Unitary.coe_star, star_star]

end QPRestrict
