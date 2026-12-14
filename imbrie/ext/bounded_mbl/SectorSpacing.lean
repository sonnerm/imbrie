import imbrie.ext.bounded_mbl.ChargeSpectrum

/-! # Conditional level spacing within each magnetization sector suffices -/

open MBL Matrix MeasureTheory
open scoped ENNReal

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- The field-shift slopes are even integers apart. -/
theorem blockCharge_eq_count (S : Finset (Fin L)) (s : Config L) :
    blockCharge S s = S.card-2*((S.filter (fun i => s i=1)).card:ℝ) := by
  have site (i : Fin L) : (Anderson.zsign (s i)).re=1-2*(if s i=1 then (1:ℝ) else 0) := by
    by_cases eq : s i=1 <;> norm_num [Anderson.zsign,eq]
  simp only [blockCharge,site,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp

theorem blockCharge_separation (S : Finset (Fin L)) {s t : Config L} (ne : blockCharge S s ≠ blockCharge S t) :
    2 ≤ |blockCharge S s-blockCharge S t| := by
  simp only [blockCharge_eq_count] at *
  let n := (S.filter fun i => s i=1).card
  let m := (S.filter fun i => t i=1).card
  change (S.card:ℝ)-2*n ≠ S.card-2*m at ne
  change 2 ≤ |((S.card:ℝ)-2*n)-(S.card-2*m)|
  by_cases lt : n < m
  · have h : (n:ℝ)+1 ≤ m := by exact_mod_cast lt
    exact (le_abs_self _).trans' (by linarith)
  · have gr : m < n := by
      by_contra h
      have eq : n=m := by omega
      exact ne (by rw [eq])
    have h : (m:ℝ)+1 ≤ n := by exact_mod_cast gr
    exact (neg_le_abs _).trans' (by linarith)

theorem chargePinch_univ (J Δ : ℝ) (ω : Disorder) (o L : ℕ) :
    chargePinch Finset.univ (boxHam J Δ ω o L)=boxHam J Δ ω o L := by
  rw [chargePinch_boxHam,boxHam_eq_zero_add_hopping J Δ]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k.val+1<L <;> simp [cutBond,hk]

/-- At positive length the anchor can be any site of the box. -/
def SameSectorSep (J Δ : ℝ) (ω : Disorder) (o : ℕ) (i : Fin L) (δ : ℝ) : Prop :=
  ∀ s t : Config L,s ≠ t → blockCharge Finset.univ s=blockCharge Finset.univ t →
    δ ≤ |chargeEnergy J Δ o Finset.univ i ω s-chargeEnergy J Δ o Finset.univ i ω t|

def SectorLLA (J Δ ν C : ℝ) : Prop :=
  ∀ (o L : ℕ) (i : Fin L) (δ : ℝ),0 < δ →
    law {ω | ¬ SameSectorSep J Δ ω o i δ} ≤ ENNReal.ofReal (δ^ν*C^L)

private theorem sep_of_same_multiset {n : Type*} [Fintype n] (f g : n → ℝ)
    (same : Finset.univ.val.map f=Finset.univ.val.map g) {δ : ℝ} (hd : 0 < δ)
    (sep : ∀ s t,s ≠ t → δ ≤ |f s-f t|) : ∀ s t,s ≠ t → δ ≤ |g s-g t| := by
  classical
  have inj : Function.Injective f := by
    intro s t h
    by_contra ne
    simpa [h,hd.not_ge] using sep s t ne
  have nd := (Finset.univ : Finset n).nodup.map inj
  rw [same] at nd
  have injG := (Multiset.nodup_map_iff_inj_on (Finset.univ : Finset n).nodup).mp nd
  have rep (s : n) : ∃ t,f t=g s := by
    have mem : g s ∈ Finset.univ.val.map g := Multiset.mem_map.mpr ⟨s,Finset.mem_univ _,rfl⟩
    rw [← same] at mem
    obtain ⟨t,_,ht⟩ := Multiset.mem_map.mp mem
    exact ⟨t,ht⟩
  intro s t ne
  obtain ⟨u,hu⟩ := rep s
  obtain ⟨v,hv⟩ := rep t
  rw [← hu,← hv]
  apply sep
  intro eq
  exact ne (injG _ (Finset.mem_univ _) _ (Finset.mem_univ _) (hu.symm.trans ((congrArg f eq).trans hv)))

private theorem box_sep_iff_charge (J Δ : ℝ) (ω : Disorder) (o : ℕ) (i : Fin L) {δ : ℝ} (hd : 0 < δ) :
    BoxSep J Δ ω o L δ ↔ ∀ s t : Config L,s ≠ t →
      δ ≤ |chargeEnergy J Δ o Finset.univ i ω s-chargeEnergy J Δ o Finset.univ i ω t| := by
  let E := chargeEnergy J Δ o Finset.univ i ω
  let H := boxHam J Δ ω o L
  obtain ⟨U,_,di⟩ := chargeEnergy_exact J Δ o Finset.univ i ω
  rw [chargePinch_univ] at di
  have ch : (diagonal (fun s => (E s:ℂ))).charpoly=H.charpoly := by
    change (diagonal (fun s => (chargeEnergy J Δ o Finset.univ i ω s:ℂ))).charpoly=_
    rw [← di,MBL.Imbrie.inEigenbasis,Matrix.charpoly_mul_comm,← mul_assoc,Unitary.coe_star_mul_self,one_mul]
  have mult : Finset.univ.val.map (fun s => (E s:ℂ))=Finset.univ.val.map (fun s => (boxEig J Δ ω o L s:ℂ)) := by
    change _=Finset.univ.val.map (RCLike.ofReal ∘ (boxHam_isHermitian J Δ ω o L).eigenvalues)
    rw [← (boxHam_isHermitian J Δ ω o L).roots_charpoly_eq_eigenvalues,show boxHam J Δ ω o L=H from rfl,
      ← ch,Matrix.charpoly_diagonal,Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  have same : Finset.univ.val.map E=Finset.univ.val.map (boxEig J Δ ω o L) := by
    simpa only [Multiset.map_map,Function.comp_def,Complex.ofReal_re] using congrArg (Multiset.map Complex.re) mult
  exact ⟨sep_of_same_multiset _ _ same.symm hd,sep_of_same_multiset _ _ same hd⟩

theorem LLA.toSectorLLA {J Δ ν C : ℝ} (lla : LLA J Δ ν C) : SectorLLA J Δ ν C := by
  intro o L i δ hd
  refine (measure_mono ?_).trans (lla o L δ hd)
  intro ω bad sep
  exact bad (fun s t ne _ => (box_sep_iff_charge J Δ ω o i hd).mp sep s t ne)

/-- The union over *all* cross-sector pairs has exponent one under uniform
fields, with no spacing hypothesis on the interacting Hamiltonian. -/
theorem law_cross_sector_spacing (J Δ : ℝ) (o : ℕ) (i : Fin L) (δ : ℝ) (hd : 0 ≤ δ) :
    law {ω | ∃ s t : Config L,blockCharge Finset.univ s ≠ blockCharge Finset.univ t ∧
      |chargeEnergy J Δ o Finset.univ i ω s-chargeEnergy J Δ o Finset.univ i ω t| < δ} ≤ ENNReal.ofReal (δ*8^L) := by
  let E := chargeEnergy J Δ o Finset.univ i
  let W (p : Config L × Config L) := {ω : Disorder | blockCharge Finset.univ p.1 ≠ blockCharge Finset.univ p.2 ∧
    |E ω p.1-E ω p.2| < δ}
  have window (p : Config L × Config L) : law (W p) ≤ ENNReal.ofReal (L*δ) := by
    by_cases ne : blockCharge Finset.univ p.1 ≠ blockCharge Finset.univ p.2
    · have bound := law_exact_charge_gap J Δ o Finset.univ i (Finset.mem_univ _) p.1 p.2 ne 0 δ hd
      refine (measure_mono (t := {ω | |E ω p.1-E ω p.2-0| ≤ δ}) (fun ω h => by simpa using h.2.le)).trans ?_
      refine bound.trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [Finset.card_univ,Fintype.card_fin]
      exact div_le_self (by positivity) ((by norm_num : (1:ℝ) ≤ 2).trans (blockCharge_separation _ ne))
    · simp [W,ne]
  refine (measure_mono (t := ⋃ p,W p) ?_).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  · rintro ω ⟨s,t,ne,sm⟩
    exact Set.mem_iUnion.mpr ⟨(s,t),ne,sm⟩
  · calc
      _ ≤ ∑ _ : Config L × Config L,ENNReal.ofReal (L*δ) := Finset.sum_le_sum fun p _ => window p
      _ = ENNReal.ofReal ((2:ℝ)^L*2^L*(L*δ)) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^L*2^L),
          ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^L),ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
        simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have size : (L:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast L.lt_two_pow_self.le
        calc
          _ ≤ 2^L*2^L*(2^L*δ) := by gcongr
          _ = δ*8^L := by rw [show (8:ℝ)=2*2*2 by norm_num,mul_pow,mul_pow]; ring

/-- The original spacing hypothesis follows from same-sector LLA after
allowing exponent min(ν,1) and a larger exponential constant. -/
theorem SectorLLA.toLLA {J Δ ν C : ℝ} (sec : SectorLLA J Δ ν C) (hn : 0 < ν) :
    LLA J Δ (min ν 1) (2*max |C| 8) := by
  intro o L δ hd
  cases L with
  | zero =>
    have empty : {ω | ¬ BoxSep J Δ ω o 0 δ}=∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun ω bad => bad (fun s t ne => (ne (Subsingleton.elim s t)).elim))
    rw [empty,measure_empty]
    exact bot_le
  | succ n =>
    let L := n+1
    let i : Fin L := ⟨0,by omega⟩
    let M := max |C| 8
    have mone : 1 ≤ M := le_trans (by norm_num) (le_max_right ..)
    have powM : 1 ≤ (2*M)^L := one_le_pow₀ (by linarith : (1:ℝ) ≤ 2*M)
    by_cases big : 1 ≤ δ
    · refine (measure_mono (μ := law) (Set.subset_univ _)).trans ?_
      rw [measure_univ,← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow big (le_min hn.le zero_le_one)) powM)
    have small := (lt_of_not_ge big).le
    let cross := {ω | ∃ s t : Config L,blockCharge Finset.univ s ≠ blockCharge Finset.univ t ∧
      |chargeEnergy J Δ o Finset.univ i ω s-chargeEnergy J Δ o Finset.univ i ω t| < δ}
    have cover : {ω | ¬ BoxSep J Δ ω o L δ} ⊆ {ω | ¬ SameSectorSep J Δ ω o i δ} ∪ cross := by
      intro ω bad
      by_cases same : SameSectorSep J Δ ω o i δ
      · right
        by_contra nc
        apply bad ((box_sep_iff_charge J Δ ω o i hd).mpr ?_)
        intro s t ne
        by_cases eq : blockCharge Finset.univ s=blockCharge Finset.univ t
        · exact same s t ne eq
        · exact le_of_not_gt fun lt => nc ⟨s,t,eq,lt⟩
      · exact Or.inl same
    have hp : δ^ν ≤ δ^(min ν 1) := Real.rpow_le_rpow_of_exponent_ge hd small (min_le_left ..)
    have hp' : δ ≤ δ^(min ν 1) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd small (min_le_right ν 1)
    have cv : C^L ≤ M^L := (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left ..) _)
    have eight : (8:ℝ)^L ≤ M^L := pow_le_pow_left₀ (by norm_num) (le_max_right ..) _
    have twos : (2:ℝ) ≤ 2^L := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ L by omega)
    have ppos : 0 ≤ δ^(min ν 1) := Real.rpow_nonneg hd.le _
    have major1 := (mul_le_mul_of_nonneg_left cv (Real.rpow_nonneg hd.le ν)).trans
      (mul_le_mul_of_nonneg_right hp (pow_nonneg (le_trans zero_le_one mone) _))
    have major2 := mul_le_mul hp' eight (by positivity) ppos
    let D := δ^(min ν 1)*M^L
    have major : D+D ≤ δ^(min ν 1)*(2*M)^L := by
      rw [mul_pow]
      calc
        D+D = δ^(min ν 1)*(2*M^L) := by dsimp [D]; ring
        _ ≤ _ := by gcongr
    refine (measure_mono cover).trans ((measure_union_le ..).trans ?_)
    refine (add_le_add (sec o L i δ hd) (law_cross_sector_spacing J Δ o i δ hd.le)).trans ?_
    refine (add_le_add (ENNReal.ofReal_le_ofReal major1) (ENNReal.ofReal_le_ofReal major2)).trans ?_
    change ENNReal.ofReal D+ENNReal.ofReal D ≤ _
    rw [← ENNReal.ofReal_add (by dsimp [D]; positivity) (by dsimp [D]; positivity)]
    exact ENNReal.ofReal_le_ofReal major

/-- Any proof of the original target also gives the same physical conclusion
assuming spacing only within each total magnetization sector. -/
theorem PStatement.of_sector_input (h : PStatement) (Δ ν C : ℝ) (hn : 0 < ν) :
    ∃ J₀ : ℝ,0 < J₀ ∧ ∀ J : ℝ,|J| ≤ J₀ → SectorLLA J Δ ν C →
      ∃ β,IsPLIOMLocalized law (hamiltonian J Δ) β := by
  obtain ⟨J₀,pos,close⟩ := h Δ (min ν 1) (2*max |C| 8) (lt_min hn zero_lt_one)
  exact ⟨J₀,pos,fun J small sec => close J small (sec.toLLA hn)⟩

end BoundedMBL
