import imbrie.LLAStepBoundary1

/-! Group the Hamiltonian by endpoints, define the frozen cut charges, and bundle the shells. -/
noncomputable section
open MBL MFI NormedSpace
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.LLAStep
open BoundedMBL (Interaction)
open ImbrieModel.FrozenSector (Interval)
open ImbrieModel.IntervalAverage
namespace Boundary
variable {L n : ℕ} {κ : ℕ → Type} [∀ j, Fintype (κ j)]
variable (A : (j : ℕ) → Interaction L (κ j))

/-- Nearest active cut (physical ends are skipped). Used only in a proper window. -/
def cutDistance (I : Interval L n) (k : ℕ) : ℕ :=
  if I.start = 0 then Nat.dist k (I.start+n) else
  if I.start+n = L then Nat.dist k I.start else
  min (Nat.dist k I.start) (Nat.dist k (I.start+n))

theorem closest_cut (I : Interval L n) (k : ℕ) (h : ¬ (I.start = 0 ∧ n = L)) :
    (0 < I.start ∧ Nat.dist k I.start = cutDistance I k) ∨
    (I.start+n < L ∧ Nat.dist k (I.start+n) = cutDistance I k) := by
  have hf := I.fits
  unfold cutDistance
  split
  · right; exact ⟨by omega, rfl⟩
  split
  · left; exact ⟨by omega, rfl⟩
  rcases le_total (Nat.dist k I.start) (Nat.dist k (I.start+n)) with hl | hr
  · exact Or.inl ⟨by omega, (min_eq_left hl).symm⟩
  · exact Or.inr ⟨by omega, (min_eq_right hr).symm⟩

theorem far_side (I : Interval L n) (k : ℕ) (hk : 0 < cutDistance I k) :
    (rootSites L k ⊆ sites I ∧ Far (rootSites L k) (sites I) (cutDistance I k)) ∨
    (rootSites L k ⊆ (sites I)ᶜ ∧ Far (rootSites L k) (sites I)ᶜ (cutDistance I k)) := by
  have hleft (h : 0 < I.start) : cutDistance I k ≤ Nat.dist k I.start := by
    simp only [cutDistance, Nat.ne_of_gt h, ↓reduceIte]
    split
    · exact le_rfl
    · exact min_le_left _ _
  have hright (h : I.start+n < L) : cutDistance I k ≤ Nat.dist k (I.start+n) := by
    unfold cutDistance
    split
    · exact le_rfl
    · simp [Nat.ne_of_lt h]
  have hf := I.fits
  by_cases inside : (I.start = 0 ∨ I.start < k) ∧ (I.start+n = L ∨ k < I.start+n)
  · left
    constructor
    · intro x hx
      simp only [rootSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [mem_sites]
      omega
    · intro x hx y hy
      simp only [rootSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [mem_sites] at hy
      by_cases hl : y.val < I.start
      · have hh := hleft (by omega)
        unfold Nat.dist at *
        omega
      · have hh := hright (by omega)
        unfold Nat.dist at *
        omega
  · right
    constructor
    · intro x hx
      simp only [rootSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_compl, mem_sites]
      by_cases hl : 0 < I.start ∧ k ≤ I.start
      · have hh := hleft hl.1
        unfold Nat.dist at hh
        omega
      · have hh := hright (by omega)
        unfold Nat.dist at hh
        omega
    · intro x hx y hy
      simp only [Finset.mem_compl, not_not, mem_sites] at hy
      simp only [rootSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_cases hl : 0 < I.start ∧ k ≤ I.start
      · have hh := hleft hl.1
        unfold Nat.dist at *
        omega
      · have hh := hright (by omega)
        unfold Nat.dist at *
        omega

theorem root_card (L k : ℕ) : (rootSites L k).card ≤ 2 := by
  have sub : (rootSites L k).image Fin.val ⊆ {k-1,k} := by
    rintro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    simp only [rootSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  exact (Finset.card_le_card sub).trans Finset.card_le_two

theorem root_interval (L k : ℕ) : IsInterval (rootSites L k) := by
  intro x hx y hy z hz
  simp only [rootSites, Finset.mem_filter, Finset.mem_univ, true_and] at *
  have hh := Finset.mem_Icc.mp hz
  change x.val ≤ z.val ∧ z.val ≤ y.val at hh
  omega

def onsite (γ : ℝ) (ω : Disorder) (o : ℤ) (i : Fin L) : Op L :=
  (field ω (o+i.val) : ℂ) • siteOp i (pauli 2) + flipTerm γ ω o i

def node (γ : ℝ) (ω : Disorder) (o : ℤ) (L k : ℕ) : Op L :=
  if hk : k < L+1 then bondTerm ω o ⟨k,hk⟩ +
    (if hi : k < L then onsite γ ω o ⟨k,hi⟩ else 0) else 0

theorem node_sum (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) :
    boxHam γ ω o L = ∑ k ∈ Finset.range (L+1), node γ ω o L k := by
  rw [atomSum, ← Fin.sum_univ_eq_sum_range]
  simp only [node, Fin.is_lt, ↓reduceDIte, Finset.sum_add_distrib]
  have hb : (∑ k : Fin (L+1), if h : k.val < L then onsite γ ω o ⟨k.val,h⟩ else 0) =
      ∑ i : Fin L, onsite γ ω o i := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, ↓reduceDIte, add_zero]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  rw [hb]
  simp only [onsite, Finset.sum_add_distrib]
  abel

theorem node_support (γ : ℝ) (ω : Disorder) (o : ℤ) (L k : ℕ) :
    SupportedOn (rootSites L k) (node γ ω o L k) := by
  unfold node
  split
  · apply IntervalAverage.SupportedOn.add'
    · apply bond_support
      · intro j hj
        unfold leftEnd at hj
        split at hj
        · obtain rfl := Option.mem_some_iff.mp hj
          simp [rootSites]; omega
        · contradiction
      · intro j hj
        unfold rightEnd at hj
        split at hj
        · obtain rfl := Option.mem_some_iff.mp hj
          simp [rootSites]
        · contradiction
    · split
      · rename_i h
        have hi : (⟨k,h⟩ : Fin L) ∈ rootSites L k := by simp [rootSites]
        exact IntervalAverage.SupportedOn.add'
          (fun j hj P => ((supportedOn_siteOp hi _) j hj P).smul_right _)
          (fun j hj P => ((supportedOn_siteOp hi _) j hj P).smul_right _)
      · exact supportedOn_zero _
  · exact supportedOn_zero _

theorem node_norm (γ : ℝ) (ω : Disorder) (o : ℤ) (L k : ℕ)
    (hw : ∀ x, |field ω x| ≤ 1 ∧ |transverse ω x| ≤ 1 ∧ |bond ω x| ≤ 1) :
    ‖node γ ω o L k‖ ≤ 3 * max 1 |γ| := by
  have h₁ := le_max_left (1 : ℝ) |γ|
  have h₂ := le_max_right (1 : ℝ) |γ|
  unfold node
  split
  · rename_i hk
    have hJ := bond_norm ω o (⟨k,hk⟩ : Fin (L+1)) (hw _).2.2
    split
    · rename_i hi
      let i : Fin L := ⟨k,hi⟩
      have hz := field_norm ω o i (hw _).1
      have hx := flip_norm γ ω o i (hw _).2.1
      exact (norm_add_le _ _).trans (by
        have ht : ‖onsite γ ω o i‖ ≤ _ := norm_add_le _ _
        linarith)
    · rw [add_zero]
      linarith
  · rw [norm_zero]
    linarith

def averaged (Q : Finset (Fin L)) : Op L →+ Op L :=
  AddMonoidHom.mk' (localize Q) (IntervalAverage.localize_add Q)

def flow (m : ℕ) : Op L →+ Op L :=
  AddMonoidHom.mk' (heis A m) (by
    intro X Y
    induction m generalizing X Y with
    | zero => rfl
    | succ m ih => simp only [heis, mul_add, add_mul, ih])

def residue (S : Finset (Fin L)) : Op L →+ Op L := AddMonoidHom.id _ - averaged S

theorem heis_average (Q : Finset (Fin L)) (m : ℕ) (X : Op L) :
    heis (restrictFamily A Q) m (localize Q X) = localize Q (heis (restrictFamily A Q) m X) := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih =>
    let G := (restrictTo (A m) Q).total
    have hG : SupportedOn Q G := supportedOn_total_restrictTo _ _
    change heis _ m (exp (-G) * localize Q X * exp G) = localize Q (heis _ m (exp (-G) * X * exp G))
    rw [← localize_mul_left (supportedOnExp _ _ _ (supportedOn_neg hG)),
      ← localize_mul_right (supportedOnExp _ _ _ hG), ih]

def difference (Q : Finset (Fin L)) (m : ℕ) : Op L →+ Op L :=
  (averaged Q).comp (flow A m) - (flow (restrictFamily A Q) m).comp (averaged Q)

theorem residue_bound {S : Finset (Fin L)} {Z : Op L} (hs : SupportedOn S Z) (X : Op L) :
    ‖residue S X‖ ≤ 2 * ‖X-Z‖ := norm_sub_localize_le_two hs X

theorem scalar_support (S : Finset (Fin L)) (z : ℂ) : SupportedOn S (z • (1 : Op L)) :=
  fun j hj P => ((supportedOn_one S) j hj P).smul_right _

theorem shifted_price (γ μ ν : ℝ) {d t : ℕ} (hd : t ≤ d) :
    unitPrice γ μ ν d = unitPrice γ μ ν t * Real.exp (-ν) ^ (d-t) := by
  unfold unitPrice
  rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, Nat.cast_sub hd]
  congr 2
  ring

theorem bundle (I : Interval L n) (b : ℕ) (hf : ¬ (I.start = 0 ∧ n = L))
    (V : ℕ → Op L) (U : Op L) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : ‖U‖ ≤ 4*p)
    (hv : ∀ k ∈ Finset.range (L+1), ‖V k‖ ≤ if cutDistance I k ≤ b/2 then 12*p
      else 6*p*q^(cutDistance I k-b/2)) :
    ∃ (N : ℕ) (X : Op L) (Y : ℕ → Op L),
      (∑ k ∈ Finset.range (L+1), V k) - U = X + ∑ d ∈ Finset.range N, Y d ∧
      ‖X‖ ≤ 64 * ((b : ℝ)+1)*p ∧ ∀ k < N, ‖Y k‖ ≤ 32*p*q^k := by
  let D := Finset.range (L+1)
  let t := b/2
  let near := D.filter fun k => cutDistance I k ≤ t
  let far := D.filter fun k => ¬cutDistance I k ≤ t
  let f (k : ℕ) := cutDistance I k - t
  let N := D.sup f + 1
  let fiber (d : ℕ) := far.filter fun k => f k = d
  have partition : ∑ d ∈ Finset.range N, ∑ k ∈ fiber d, V k = ∑ k ∈ far, V k := by
    apply Finset.sum_fiberwise_of_maps_to
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_filter.mp hk).1))
  have split : (∑ k ∈ near, V k) + ∑ k ∈ far, V k = ∑ k ∈ D, V k :=
    Finset.sum_filter_add_sum_filter_not D _ _
  refine ⟨N, (∑ k ∈ near, V k)-U, fun d => ∑ k ∈ fiber d, V k, ?_, ?_, ?_⟩
  · rw [partition, ← split]; abel
  · have sub : near ⊆ D.filter (fun k => Nat.dist k I.start ≤ t ∨ Nat.dist k (I.start+n) ≤ t) := by
      intro k hk
      obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hm, (closest_cut I k hf).imp
        (fun hh => hh.2.le.trans hd) (fun hh => hh.2.le.trans hd)⟩
    have card := (Finset.card_le_card sub).trans (near_count (L+1) I.start (I.start+n) t)
    have hh : (near.card : ℝ) ≤ 4*(t : ℝ)+2 := by exact_mod_cast card
    have hV : ‖∑ k ∈ near, V k‖ ≤ near.card * (12*p) := by
      apply (norm_sum_le _ _).trans
      simpa using (Finset.sum_le_sum (s := near) (g := fun _ => 12*p) fun k hk => by
        have hh := Finset.mem_filter.mp hk
        simpa [show cutDistance I k ≤ b/2 from hh.2] using hv k hh.1)
    have ht : (t : ℝ) ≤ b := by exact_mod_cast Nat.div_le_self b 2
    apply (norm_sub_le _ _).trans
    linarith [mul_le_mul_of_nonneg_right hh (show (0 : ℝ) ≤ 12 * p by linarith),
      mul_le_mul_of_nonneg_right ht (show (0 : ℝ) ≤ 48 * p by linarith),
      mul_nonneg (Nat.cast_nonneg b) hp]
  · intro d hd
    have sub : fiber d ⊆ D.filter (fun k => Nat.dist k I.start = t+d ∨
        Nat.dist k (I.start+n) = t+d) := by
      intro k hk
      obtain ⟨hfar,he⟩ := Finset.mem_filter.mp hk
      obtain ⟨hm,hk'⟩ := Finset.mem_filter.mp hfar
      have eq : cutDistance I k = t+d := by change cutDistance I k - t = d at he; omega
      exact Finset.mem_filter.mpr ⟨hm, (closest_cut I k hf).imp (fun hh => hh.2.trans eq)
        (fun hh => hh.2.trans eq)⟩
    have hh : ((fiber d).card : ℝ) ≤ 4 := by
      exact_mod_cast (Finset.card_le_card sub).trans (far_count (L+1) I.start (I.start+n) (t+d))
    have hV : ‖∑ k ∈ fiber d, V k‖ ≤ (fiber d).card * (6*p*q^d) := by
      apply (norm_sum_le _ _).trans
      simpa using (Finset.sum_le_sum (s := fiber d) (g := fun _ => 6*p*q^d) fun k hk => by
        obtain ⟨hk', he⟩ := Finset.mem_filter.mp hk
        obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hk'
        have he' : cutDistance I k-b/2 = d := he
        simpa [show ¬ cutDistance I k ≤ b/2 from hn, he'] using hv k hm)
    have hpos : 0 ≤ 6*p*q^d := by positivity
    linarith [mul_le_mul_of_nonneg_right hh hpos, mul_nonneg hp (pow_nonneg hq d)]

def leftCharge (I : Interval L n) (hn : 0 < n) (ω : Disorder) (o : ℤ) : Op L :=
  if 0 < I.start then (bond ω (o+I.start-1) : ℂ) • siteOp (I.site ⟨0,hn⟩) (pauli 2) else 0

def rightCharge (I : Interval L n) (hn : 0 < n) (ω : Disorder) (o : ℤ) : Op L :=
  if I.start+n < L then (bond ω (o+I.start+n-1) : ℂ) •
    siteOp (I.site ⟨n-1, Nat.sub_lt hn Nat.one_pos⟩) (pauli 2) else 0

end Boundary

end ImbrieModel.LLAStep
