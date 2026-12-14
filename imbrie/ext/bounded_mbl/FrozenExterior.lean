import imbrie.ext.bounded_mbl.ChargeSpectrum

/-! # Dirichlet boxes with arbitrary frozen exterior spins -/
open MBL Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedMBL.FrozenExterior

variable {L : ℕ}

abbrev Inner (S : Finset (Fin L)) := S → Fin 2

/-- Embed an internal configuration with the exterior fixed to b. -/
def fill (S : Finset (Fin L)) (b : Config L) (u : Inner S) : Config L :=
  fun k => if h : k∈S then u ⟨k,h⟩ else b k

theorem fill_injective (S : Finset (Fin L)) (b : Config L) : Function.Injective (fill S b) := by
  intro u v eq; funext k
  simpa [fill,k.property] using congrFun eq k.val

/-- Exterior sites at distance one from the active set. -/
def boundary (S : Finset (Fin L)) := Finset.univ.filter fun k : Fin L =>
  k∉S ∧ ∃ j ∈ S, Nat.dist k.val j.val=1

theorem hop_fixed (S : Finset (Fin L)) (b c : Config L) (u v : Inner S)
    (k l : Fin L) (kl : k≠l) :
    hop k l (fill S b u) (fill S b v)=hop k l (fill S c u) (fill S c v) := by
  have vanish (d : Config L) (exterior : k∉S ∨ l∉S) : hop k l (fill S d u) (fill S d v)=0 := by
    by_contra nz
    obtain ⟨ne,swap⟩ := hop_labels k l kl _ _ nz
    rcases exterior with hk|hl
    · have val := congrFun swap k
      simp only [Function.comp_apply,Equiv.swap_apply_left] at val
      apply ne; simpa only [fill,dite_eq_right hk] using val
    · have val := congrFun swap l
      simp only [Function.comp_apply,Equiv.swap_apply_right] at val
      apply ne; simpa only [fill,dite_eq_right hl] using val.symm
  by_cases hk : k∈S
  · by_cases hl : l∈S
    · have outside (d : Config L) : (∀ j,j≠k → j≠l → fill S d u j=fill S d v j) ↔
          ∀ j : S,j.val≠k → j.val≠l → u j=v j := by
        constructor
        · intro h j jk jl; simpa [fill,j.property] using h j.val jk jl
        · intro h j jk jl; by_cases hj : j∈S
          · simpa [fill,hj] using h ⟨j,hj⟩ jk jl
          · simp [fill,hj]
      simp only [hop,Matrix.add_apply,Anderson.siteOp_mul_siteOp_apply kl,outside]
      simp only [fill,dite_eq_left hk,dite_eq_left hl]
    · rw [vanish b (Or.inr hl),vanish c (Or.inr hl)]
  · rw [vanish b (Or.inl hk),vanish c (Or.inl hk)]

/-- Diagonal entry relative to a fixed internal reference. -/
private def relative (S : Finset (Fin L)) (b : Config L) (u v ref : Inner S) (H : Op L) :=
  H (fill S b u) (fill S b v) - (if u=v then H (fill S b ref) (fill S b ref) else 0)

private theorem field_relative (S : Finset (Fin L)) (b c : Config L) (u v ref : Inner S) (k : Fin L) :
    relative S b u v ref (siteOp k (pauli 2))=relative S c u v ref (siteOp k (pauli 2)) := by
  by_cases eq : u=v
  · subst v
    by_cases hk : k∈S <;> simp [relative,Anderson.siteOp_pauli_two,fill,hk]
  · simp [relative,eq,Anderson.siteOp_pauli_two,diagonal_apply_ne _ ((fill_injective S b).ne eq),
      diagonal_apply_ne _ ((fill_injective S c).ne eq)]

private theorem zz_relative (S : Finset (Fin L)) (b c : Config L)
    (agree : ∀ k∈boundary S,b k=c k) (u v ref : Inner S) (k l : Fin L) (adj : Nat.dist k.val l.val=1) :
    relative S b u v ref (zz k l)=relative S c u v ref (zz k l) := by
  have diag : zz k l=diagonal (fun s : Config L => Anderson.zsign (s k)*Anderson.zsign (s l)) := by
    rw [zz,Anderson.siteOp_pauli_two,Anderson.siteOp_pauli_two,diagonal_mul_diagonal]
  by_cases eq : u=v
  · subst v
    by_cases hk : k∈S <;> by_cases hl : l∈S
    · simp [relative,diag,fill,hk,hl]
    · have eq := agree l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,k,hk,(Nat.dist_comm ..).trans adj⟩)
      simp [relative,diag,fill,hk,hl,eq]
    · have eq := agree k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,l,hl,adj⟩)
      simp [relative,diag,fill,hk,hl,eq]
    · simp [relative,diag,fill,hk,hl]
  · simp [relative,eq,diag,diagonal_apply_ne _ ((fill_injective S b).ne eq),
      diagonal_apply_ne _ ((fill_injective S c).ne eq)]

/-- Physical many-body Dirichlet matrix, centered at the diagonal energy
of one fixed internal configuration. -/
def centered (S : Finset (Fin L)) (b : Config L) (ref : Inner S) (H : Op L) : Matrix (Inner S) (Inner S) ℂ :=
  H.submatrix (fill S b) (fill S b) - H (fill S b ref) (fill S b ref) • 1

/-- Changing spectators beyond the immediate neighbors of S leaves its
entire centered Dirichlet matrix identical, at every internal density. -/
theorem centered_eq (S : Finset (Fin L)) (b c : Config L) (agree : ∀ k∈boundary S,b k=c k)
    (ref : Inner S) (J Δ : ℝ) (ω : Disorder) (o : ℕ) :
    centered S b ref (boxHam J Δ ω o L)=centered S c ref (boxHam J Δ ω o L) := by
  ext u v
  let P (H : Op L) := relative S b u v ref H=relative S c u v ref H
  have add {H K} (h : P H) (g : P K) : P (H+K) := by
    dsimp only [P,relative,Matrix.add_apply] at *; split_ifs at * <;> linear_combination h+g
  have smul (z : ℂ) {H} (h : P H) : P (z • H) := by
    dsimp only [P,relative,Matrix.smul_apply,smul_eq_mul] at *; split_ifs at * <;> linear_combination z*h
  have zero : P 0 := by simp [P,relative]
  have terms (k : Fin L) : P ((ω (o+k.val):ℂ) • siteOp k (pauli 2) +
      if h : k.val+1<L then (J:ℂ) • hop k ⟨k.val+1,h⟩ + (Δ:ℂ) • zz k ⟨k.val+1,h⟩ else 0) := by
    apply add (smul _ (field_relative ..))
    split_ifs with h
    · let l : Fin L := ⟨k.val+1,h⟩
      have ne : k ≠ l := by intro eq; have := congrArg Fin.val eq; dsimp [l] at this; omega
      have adj : Nat.dist k.val l.val=1 := by unfold Nat.dist; dsimp [l]; omega
      apply add _ (smul _ (zz_relative S b c agree u v ref k l adj))
      apply smul
      change relative S b u v ref (hop k l)=relative S c u v ref (hop k l)
      unfold relative
      rw [hop_fixed S b c u v k l ne,hop_fixed S b c ref ref k l ne]
    · exact zero
  have allTerms : P (boxHam J Δ ω o L) := Finset.sum_induction _ _ (fun _ _ ha hb => add ha hb) zero (fun k _ => terms k)
  dsimp only [P,relative] at allTerms
  simpa only [centered,Matrix.sub_apply,submatrix_apply,Matrix.smul_apply,one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero] using allTerms

/-- There are at most two exterior neighbors of a contiguous interval. -/
theorem card_boundary_Icc (a b : Fin L) : (boundary (Finset.Icc a b)).card ≤ 2 := by
  let D := (boundary (Finset.Icc a b)).image Fin.val
  have sub : D ⊆ {a.val-1,b.val+1} := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨_,out,l,inside,adj⟩ := Finset.mem_filter.mp hj
    simp only [Finset.mem_Icc] at inside out
    change ¬(a.val≤j.val ∧ j.val≤b.val) at out
    change a.val≤l.val ∧ l.val≤b.val at inside
    simp only [Finset.mem_insert,Finset.mem_singleton]
    unfold Nat.dist at adj; omega
  have card := Finset.card_le_card sub
  rw [show D.card=(boundary (Finset.Icc a b)).card from Finset.card_image_of_injective _ Fin.val_injective] at card
  exact card.trans (Finset.card_insert_le .. |>.trans (by simp))

/-- On an interval, the union over all frozen spin backgrounds costs at
most four times the probability of one background. Tests may use the
disorder as well as the centered many-body matrix. -/
theorem law_any_exterior (a b : Fin L) (ref : Inner (Finset.Icc a b)) (J Δ : ℝ) (o : ℕ)
    (test : Disorder → Matrix (Inner (Finset.Icc a b)) (Inner (Finset.Icc a b)) ℂ → Prop)
    (ε : ℝ≥0∞) (one : ∀ c : Config L,
      law {ω | test ω (centered (Finset.Icc a b) c ref (boxHam J Δ ω o L))} ≤ ε) :
    law {ω | ∃ c : Config L,test ω (centered (Finset.Icc a b) c ref (boxHam J Δ ω o L))} ≤ 4*ε := by
  classical
  let S := Finset.Icc a b
  let D := boundary S
  let pick (p : D → Fin 2) (k : Fin L) : Fin 2 := if h : k∈D then p ⟨k,h⟩ else 0
  let E (p : D → Fin 2) := {ω | test ω (centered S (pick p) ref (boxHam J Δ ω o L))}
  apply (measure_mono (t := ⋃ p,E p) ?_).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  · rintro ω ⟨c,h⟩
    let p (k : D) := c k.val
    apply Set.mem_iUnion.mpr; refine ⟨p,?_⟩
    change test ω (centered S (pick p) ref _)
    rwa [centered_eq S (pick p) c (fun k hk => by simp [pick,p,show k∈D from hk])]
  · have card : Fintype.card (D → Fin 2) ≤ 4 := by
      simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
      exact (Nat.pow_le_pow_right (by decide : 0<2) (card_boundary_Icc a b)).trans (by decide)
    calc
      _ ≤ ∑ _p : D → Fin 2, ε := Finset.sum_le_sum fun p _ => one (pick p)
      _ = (Fintype.card (D → Fin 2):ℝ≥0∞)*ε := by simp [nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact_mod_cast card

end BoundedMBL.FrozenExterior
