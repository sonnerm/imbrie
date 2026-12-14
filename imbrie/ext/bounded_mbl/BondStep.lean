import imbrie.ext.bounded_mbl.ShieldedWindow

/-! # Eliminating a physical hopping bond in the interacting chain -/

open MBL Matrix MBL.Imbrie MeasureTheory
open WeakLink (blockOp)
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section
namespace BoundedMBL

theorem hop_commute_site {L : ℕ} {i j k : Fin L} (hi : i ≠ k) (hj : j ≠ k)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) : Commute (hop i j) (siteOp k Q) := by
  have hc (a : Fin 3) := Commute.mul_left (Anderson.siteOp_commute hi (pauli a) Q)
    (Anderson.siteOp_commute hj (pauli a) Q)
  exact (hc 0).add_left (hc 1)

private theorem flips_hopping {L : ℕ} (J : ℝ) (x : Fin L) (hx : x.val+1 < L) :
    FlipsIn {x, ⟨x.val+1,hx⟩} (cutBond J 0 x) := by
  rintro s t ⟨k,hk,hst⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  apply HeavyTail.apply_eq_zero_of_commute_z _ k _ s t hst
  simpa [cutBond,hx] using (hop_commute_site (Ne.symm fun h => hk (Or.inl h))
    (Ne.symm fun h => hk (Or.inr h)) (pauli 2)).smul_left (J : ℂ)

private theorem blockOp_hopping {L : ℕ} (c : Composition L) (b : Fin c.length) (J : ℝ)
    (x : Fin (c.blocksFun b)) (hx : x.val+1 < c.blocksFun b) :
    blockOp c b (cutBond J 0 x) = cutBond J 0 (c.embedding b x) := by
  let y : Fin (c.blocksFun b) := ⟨x.val+1,hx⟩
  have e : (c.embedding b y).val = (c.embedding b x).val+1 := by simp [y, Composition.coe_embedding, Nat.add_assoc]
  have hg : (c.embedding b x).val+1 < L := e ▸ (c.embedding b y).isLt
  have eq : c.embedding b y = ⟨(c.embedding b x).val+1,hg⟩ := Fin.ext e
  simp only [cutBond, hx, hg, ↓reduceDIte, Complex.ofReal_zero, zero_smul, add_zero, hop,
    WeakLink.blockOp_smul, WeakLink.blockOp_add, WeakLink.blockOp_mul, WeakLink.blockOp_siteOp]
  rw [← eq]

/-- Sites at which the left end of a bond touching this block can lie. -/
def touchingBonds {L : ℕ} (c : Composition L) (b : Fin c.length) : Finset (Fin L) :=
  Finset.univ.filter fun k => c.sizeUpTo b ≤ k.val+1 ∧ k.val < c.sizeUpTo b+c.blocksFun b

private theorem touching_card {L : ℕ} (c : Composition L) (b : Fin c.length) :
    (touchingBonds c b).card ≤ c.blocksFun b + 1 := by
  have hc : (touchingBonds c b).card ≤ (Finset.Ico (c.sizeUpTo b-1) (c.sizeUpTo b+c.blocksFun b)).card := by
    apply Finset.card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro k hk
    have := (Finset.mem_filter.mp hk).2
    exact Finset.mem_Ico.mpr ⟨by omega, this.2⟩
  rw [Nat.card_Ico] at hc
  omega

private theorem hopping_fixed_off_window {L : ℕ} (c : Composition L) (b : Fin c.length)
    (S : unitaryGroup (Config L) ℂ) (hs : MFI.SupportedOn (HeavyTail.blockSites c b) (S : Op L))
    (J : ℝ) (k : Fin L) (hk : k ∉ touchingBonds c b) :
    inEigenbasis S (cutBond J 0 k) = cutBond J 0 k := by
  have hcomm : Commute (S : Op L) (cutBond J 0 k) := by
    unfold cutBond
    split_ifs with h
    · let j : Fin L := ⟨k.val+1,h⟩
      have hfar (i : Fin L) (hi : i = k ∨ i = j) : i ∉ HeavyTail.blockSites c b := by
        intro hmem
        have hh := (HeavyTail.index_eq_iff c b i).mp (Finset.mem_filter.mp hmem).2
        apply hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hi with rfl | rfl
        · omega
        · change c.sizeUpTo b ≤ k.val+1 ∧ k.val+1 < c.sizeUpTo b+c.blocksFun b at hh
          omega
      have hpair (a : Fin 3) := (hs k (hfar k (Or.inl rfl)) (pauli a)).symm.mul_right
        (hs j (hfar j (Or.inr rfl)) (pauli a)).symm
      simpa [hop, j] using ((hpair 0).add_right (hpair 1)).smul_right (J : ℂ)
    · exact Commute.zero_right _
  unfold inEigenbasis
  rw [hcomm.eq, Matrix.mul_assoc, show (S : Op L)*star (S : Op L) = 1 from Unitary.coe_mul_star_self S, mul_one]

theorem boxHam_eq_zero_add_hopping {L : ℕ} (J Δ : ℝ) (ω : Disorder) (o : ℕ) :
    boxHam J Δ ω o L = boxHam 0 Δ ω o L + ∑ k : Fin L, cutBond J 0 k := by
  unfold boxHam chainHam
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.val+1 < L <;> simp [cutBond, hk, add_comm, add_assoc]

/-- After eliminating bond `j`, `R k` is the change to each remaining hopping.
Only bonds touching the window contribute, even if the full chain is arbitrarily long. -/
def BondStep {L : ℕ} (c : Composition L) (b : Fin c.length) (j : Fin L)
    (J Δ : ℝ) (ω : Disorder) (o : ℕ) (u : ℝ) : Prop :=
  ∃ (S : unitaryGroup (Config L) ℂ) (D : Op L) (R : Fin L → Op L),
    D.IsDiag ∧ D = inEigenbasis S (boxHam 0 Δ ω o L + cutBond J 0 j) ∧
    ‖(S : Op L)-1‖ ≤ u ∧
    inEigenbasis S (boxHam J Δ ω o L) = D + ∑ k ∈ Finset.univ.erase j, (cutBond J 0 k + R k) ∧
    (∀ k, R k = inEigenbasis S (cutBond J 0 k) - cutBond J 0 k) ∧
    (∀ k, k ∉ touchingBonds c b → R k = 0) ∧
    ∑ k ∈ Finset.univ.erase j, ‖R k‖ ≤ (c.blocksFun b + 1 : ℕ) * (4*|J| * u) ∧
    MFI.SupportedOn (HeavyTail.blockSites c b) (S : Op L)

/-- A physical gap only in the window gives an exact single-bond rotation. The
sum of the norms of all induced hopping corrections is quadratic in `|J|`. -/
theorem BoxSep.single_bond_step {L : ℕ} (c : Composition L) (b : Fin c.length)
    (x : Fin (c.blocksFun b)) (hx : x.val+1 < c.blocksFun b)
    (hF : Shielded c b {x, ⟨x.val+1,hx⟩}) {J Δ δ η : ℝ} {ω : Disorder} {o : ℕ}
    (hbox : BoxSep J Δ ω (o+c.sizeUpTo b) (c.blocksFun b) δ)
    (hδ : 0 < δ) (hhop : (c.blocksFun b-1 : ℕ)*(2*|J|) ≤ η)
    (hsmall : 4*η ≤ δ) (hstep : 16*|J| ≤ δ-2*η) :
    BondStep c b (c.embedding b x) J Δ ω o (32*|J|/(δ-2*η)) := by
  let j := c.embedding b x
  let T := fun k : Fin L => cutBond J 0 k
  let y : Fin (c.blocksFun b) := ⟨x.val+1,hx⟩
  have hxy : x ≠ y := by intro he; have := congrArg Fin.val he; dsimp [y] at this; omega
  obtain ⟨S, hS, hd, hn⟩ := hbox.shielded_rotation c b hF (cutBond J 0 x)
    (cutBond_isHermitian ..) (flips_hopping J x hx) hδ hhop hsmall
    (by simpa using norm_cutBond_le J 0 x) (by linarith : 8*(2*|J|) ≤ δ-2*η)
  have hn' : ‖(S : Op L)-1‖ ≤ 32*|J|/(δ-2*η) := by
    change ‖(S : Op L)-1‖ ≤ 4*2^(Finset.card {x,y})*(2*|J|)/(δ-2*η) at hn
    norm_num [hxy] at hn
    linarith only [hn, show 16*(2*|J|)/(δ-2*η) = 32*|J|/(δ-2*η) by ring]
  rw [blockOp_hopping c b J x hx] at hd
  let D := inEigenbasis S (boxHam 0 Δ ω o L + T j)
  let R := fun k => inEigenbasis S (T k) - T k
  have zero_off (k : Fin L) (hk : k ∉ touchingBonds c b) : R k = 0 :=
    sub_eq_zero.mpr (hopping_fixed_off_window c b S hS.support J k hk)
  refine ⟨S,D,R,hd,rfl,hn',?_,fun _ => rfl,zero_off,?_,hS.support⟩
  · have split : boxHam J Δ ω o L = (boxHam 0 Δ ω o L + T j) + ∑ k ∈ Finset.univ.erase j, T k := by
      rw [boxHam_eq_zero_add_hopping]
      change _ + ∑ k, T k = _
      rw [← Finset.add_sum_erase Finset.univ T (Finset.mem_univ j), add_assoc]
    rw [split]
    simp only [D,R,T,j,inEigenbasis,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,add_sub_cancel]
  · let bound := 4*|J| * (32*|J|/(δ-2*η))
    have hnn : 0 ≤ bound := by dsimp [bound]; positivity [show 0 < δ-2*η by linarith]
    have hR (k : Fin L) : ‖R k‖ ≤ bound := by
      apply (norm_conj_sub_le S (T k)).trans
      have hb : ‖T k‖ ≤ 2*|J| := by simpa [T] using norm_cutBond_le J 0 k
      calc
        _ ≤ 2*(32*|J|/(δ-2*η))*(2*|J|) := by gcongr; positivity [show 0 < δ-2*η by linarith]
        _ = _ := by dsimp [bound]; ring
    calc
      _ ≤ ∑ k : Fin L, ‖R k‖ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..) (by intros; positivity)
      _ = ∑ k ∈ touchingBonds c b, ‖R k‖ := (Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by rw [zero_off k hk, norm_zero])).symm
      _ ≤ ∑ _k ∈ touchingBonds c b, bound := Finset.sum_le_sum fun k _ => hR k
      _ = ((touchingBonds c b).card : ℝ)*bound := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast touching_card c b) hnn

/-- LLA charges failure of this physical first step to its window alone. -/
theorem LLA.law_single_bond_step_failure_le {L : ℕ} (c : Composition L) (b : Fin c.length)
    (x : Fin (c.blocksFun b)) (hx : x.val+1 < c.blocksFun b)
    (hF : Shielded c b {x, ⟨x.val+1,hx⟩}) {J Δ δ η ν C : ℝ} (lla : LLA J Δ ν C) (o : ℕ)
    (hδ : 0 < δ) (hhop : (c.blocksFun b-1 : ℕ)*(2*|J|) ≤ η)
    (hsmall : 4*η ≤ δ) (hstep : 16*|J| ≤ δ-2*η) :
    law {ω | ¬ BondStep c b (c.embedding b x) J Δ ω o (32*|J|/(δ-2*η))} ≤
      ENNReal.ofReal (δ^ν * C^(c.blocksFun b)) :=
  by
  apply (measure_mono ?_).trans (lla (o+c.sizeUpTo b) (c.blocksFun b) δ hδ)
  intro ω hbad hbox
  exact hbad (BoxSep.single_bond_step c b x hx hF hbox hδ hhop hsmall hstep)

end BoundedMBL
