import imbrie.ext.bounded_mbl.RepairedBlockRankLaw
import imbrie.ext.bounded_mbl.BareTreeRank

/-! # Charge selection and row rank of exposed exchanges after block repair -/

open MBL Matrix MBL.Imbrie
noncomputable section
namespace BoundedMBL.RepairedBlockSpectrum

variable {L m : ℕ}

private theorem exchange_witness (U : unitaryGroup (Config L) ℂ) (a b : Fin L) (s t : Config L)
    (nz : inEigenbasis U (hop a b) s t≠0) :
    ∃ u v, (U:Op L) s u≠0 ∧ hop a b u v≠0 ∧ (U:Op L) t v≠0 := by
  by_contra none
  apply nz
  simp only [inEigenbasis,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  apply Finset.sum_eq_zero; intro v _
  by_cases z : (U:Op L) t v=0
  · simp [z]
  rw [show (∑ u, (U:Op L) s u*hop a b u v)=0 by
    apply Finset.sum_eq_zero; intro u _
    by_cases a₀ : (U:Op L) s u=0
    · simp [a₀]
    · have b₀ : hop a b u v=0 := by
        by_contra b₁; exact none ⟨u,v,a₀,b₁,z⟩
      simp [b₀],zero_mul]

/-- A nonzero boundary entry of the rotated hopping changes one unit of
half-charge at each end, with opposite signs. Only preservation of the
joint charge sectors is needed, including at spectral degeneracies. -/
theorem boundary_exchange_transfer (P : Fin L → Fin (m+1)) (edge : Fin m)
    (a b : Fin L) (s t : Config L) (U : unitaryGroup (Config L) ℂ)
    (sector : ∀ u v, charge P u≠charge P v → (U:Op L) u v=0)
    (left : P a=edge.castSucc) (right : P b=edge.succ)
    (active : inEigenbasis U (hop a b) s t≠0) :
    ∃ sign : ℤ, (sign=1 ∨ sign= -1) ∧ ∀ j, transfer P s t j=
      (if j=edge.castSucc then sign else 0)-(if j=edge.succ then sign else 0) := by
  have ends : edge.castSucc≠edge.succ := fun eq => (Nat.lt_succ_self edge.val).ne (congrArg Fin.val eq)
  have ab : a≠b := fun eq => ends ((left.symm.trans (congrArg P eq)).trans right)
  obtain ⟨u,v,su,uv,tv⟩ := exchange_witness U a b s t active
  have eqs : charge P s=charge P u := by by_contra ne; exact su (sector s u ne)
  have eqt : charge P t=charge P v := by by_contra ne; exact tv (sector t v ne)
  obtain ⟨flip,rfl⟩ := hop_labels a b ab u v uv
  let sign : ℤ := if u a=0 then 1 else -1
  have zval : (Anderson.zsign (u a)).re-(Anderson.zsign (u b)).re=2*(sign:ℝ) := by
    dsimp [sign]
    generalize u a=x at flip ⊢
    generalize u b=y at flip ⊢
    fin_cases x <;> fin_cases y <;> norm_num [Anderson.zsign] at *
  refine ⟨sign,by dsimp [sign]; split_ifs <;> simp,?_⟩
  intro j
  have tr := transfer_twice P s t j
  rw [eqs,eqt] at tr
  have sw := charge_swap_sub (block P j) a b u
  change charge P (u ∘ Equiv.swap a b) j-charge P u j=_ at sw
  have reverse : (Anderson.zsign (u b)).re-(Anderson.zsign (u a)).re= -(2*(sign:ℝ)) := by linarith
  simp only [block,Finset.mem_filter,Finset.mem_univ,true_and,left,right,reverse,zval] at sw
  apply Int.cast_injective (α:=ℝ)
  by_cases l : j=edge.castSucc <;> by_cases r : j=edge.succ <;>
    simp only [(eq_comm : edge.castSucc=j ↔ j=edge.castSucc),(eq_comm : edge.succ=j ↔ j=edge.succ)] at sw <;>
    simp [l,r,ends,Ne.symm ends] at tr sw ⊢ <;>
    first | linarith only [tr,sw] | apply Int.cast_injective (α:=ℝ); push_cast; linarith only [tr,sw]

variable {ι : Type}

/-- On distinct block edges the actual selected transition rows are onto,
even after dropping every column outside any set containing the endpoints. -/
theorem boundary_exchange_rank (P : Fin L → Fin (m+1)) (T : Finset (Fin (m+1))) (edge : ι ↪ Fin m)
    (a b : ι → Fin L) (s t : ι → Config L) (U : unitaryGroup (Config L) ℂ)
    (sector : ∀ u v, charge P u≠charge P v → (U:Op L) u v=0)
    (left : ∀ i,P (a i)=(edge i).castSucc) (right : ∀ i,P (b i)=(edge i).succ)
    (active : ∀ i,inEigenbasis U (hop (a i) (b i)) (s i) (t i)≠0)
    (inL : ∀ i,(edge i).castSucc∈T) (inR : ∀ i,(edge i).succ∈T) :
    Function.Surjective (fun x : T → ℝ => fun i => ∑ j : T, (transfer P (s i) (t i) j.val:ℝ)*x j) := by
  classical
  choose sign unit row using fun i => boundary_exchange_transfer P (edge i) (a i) (b i) (s i) (t i) U
    sector (left i) (right i) (active i)
  have live i : sign i≠0 := by rcases unit i with h | h <;> omega
  intro y
  obtain ⟨x,hx⟩ := BareTreeRank.incidence_onto edge sign live y
  refine ⟨fun j => x j.val,funext fun i => ?_⟩
  have hi := congrFun hx i
  change (∑ j, (BareTreeRank.incidence edge sign i j:ℝ)*x j)=y i at hi
  change (∑ j : T, (transfer P (s i) (t i) j.val:ℝ)*x j.val)=y i
  rw [Finset.sum_coe_sort T (fun j => (transfer P (s i) (t i) j:ℝ)*x j)]
  simp_rw [row]
  apply Eq.trans _ hi
  apply Finset.sum_subset (Finset.subset_univ T)
  intro j _ out
  have l : j≠(edge i).castSucc := fun e => out (e ▸ inL i)
  have r : j≠(edge i).succ := fun e => out (e ▸ inR i)
  simp [l,r]

/-- Distinct exposed edges retain every tested row on each subfamily. -/
theorem boundary_exchange_density [Fintype ι] (P : Fin L → Fin (m+1)) (T : Finset (Fin (m+1))) (edge : ι ↪ Fin m)
    (a b : ι → Fin L) (s t : ι → Config L) (U : unitaryGroup (Config L) ℂ)
    (sector : ∀ u v, charge P u≠charge P v → (U:Op L) u v=0)
    (left : ∀ i,P (a i)=(edge i).castSucc) (right : ∀ i,P (b i)=(edge i).succ)
    (active : ∀ i,inEigenbasis U (hop (a i) (b i)) (s i) (t i)≠0)
    (inL : ∀ i,(edge i).castSucc∈T) (inR : ∀ i,(edge i).succ∈T) :
    BareJointGaps.RankFraction (fun i j => (rows P T s t i j:ℝ)) 1 := by
  classical
  intro S
  refine ⟨S,Finset.Subset.rfl,?_,by simp⟩
  intro y
  let sub : S ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨x,hx⟩ := boundary_exchange_rank P T (sub.trans edge) (fun i => a i) (fun i => b i)
    (fun i => s i) (fun i => t i) U sector (fun i => left i) (fun i => right i)
    (fun i => active i) (fun i => inL i) (fun i => inR i) y
  refine ⟨fun j => if h:j∈T then x ⟨j,h⟩ else 0,funext fun i => ?_⟩
  have hi := congrFun hx i
  change (∑ j : T, (transfer P (s i) (t i) j.val:ℝ)*x j)=y i at hi
  apply Eq.trans _ hi
  simp only [rows]
  calc
    _ = ∑ j∈T, (transfer P (s i) (t i) j:ℝ)*(if h:j∈T then x ⟨j,h⟩ else 0) := by
      symm
      trans ∑ j∈T, ((if j∈T then transfer P (s i) (t i) j else 0:ℤ):ℝ)*
        (if h:j∈T then x ⟨j,h⟩ else 0)
      · apply Finset.sum_congr rfl; intro j hj; simp [hj]
      · apply Finset.sum_subset (Finset.subset_univ T); intro j _ hj; simp [hj]
    _ = _ := by
      rw [← Finset.sum_coe_sort T]
      simp
/-- Up to D visits to each physical boundary cost a factor D in the
inverse-gap exponent. The labels at different visits can be unrelated. -/
theorem boundary_revisit_density [Fintype ι] (P : Fin L → Fin (m+1)) (T : Finset (Fin (m+1)))
    (edge : ι → Fin m) (D : ℕ) (hd : 0<D)
    (visits : ∀ j, (Finset.univ.filter (fun i => edge i=j)).card≤D)
    (a b : ι → Fin L) (s t : ι → Config L) (U : unitaryGroup (Config L) ℂ)
    (sector : ∀ u v, charge P u≠charge P v → (U:Op L) u v=0)
    (left : ∀ i,P (a i)=(edge i).castSucc) (right : ∀ i,P (b i)=(edge i).succ)
    (active : ∀ i,inEigenbasis U (hop (a i) (b i)) (s i) (t i)≠0)
    (inL : ∀ i,(edge i).castSucc∈T) (inR : ∀ i,(edge i).succ∈T) :
    BareJointGaps.RankFraction (fun i j => (rows P T s t i j:ℝ)) (D:ℝ)⁻¹ := by
  classical
  intro S
  obtain ⟨I,inc,inj,img⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (S : Set ι) (S.image edge)
    (f:=edge) (by intro j hj; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj; exact ⟨i,hi,rfl⟩)
  have count : S.card ≤ I.card*D := calc
    _ = _ := Finset.card_eq_sum_card_image edge S
    _ ≤ ∑ _j∈S.image edge,D := Finset.sum_le_sum fun j _ => (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans (visits j)
    _ = _ := by simp [← img,Finset.card_image_of_injOn inj]
  have pos : 0<(D:ℝ) := by exact_mod_cast hd
  refine ⟨I,inc,?_,?_⟩
  · let edge' : I ↪ Fin m := ⟨fun i => edge i,fun i j e => Subtype.ext (inj i.property j.property e)⟩
    have den := boundary_exchange_density P T edge' (fun i => a i) (fun i => b i)
      (fun i => s i) (fun i => t i) U sector (fun i => left i) (fun i => right i)
      (fun i => active i) (fun i => inL i) (fun i => inR i)
    obtain ⟨V,_,onto,n⟩ := den Finset.univ
    have eq : V=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ V) (by
      simpa only [one_mul,Nat.cast_le] using n)
    subst V
    intro y
    obtain ⟨x,hx⟩ := onto (fun i => y i.val)
    exact ⟨x,funext fun i => congrFun hx ⟨i,Finset.mem_univ i⟩⟩
  · rw [inv_mul_eq_div]
    exact (div_le_iff₀ pos).mpr (by exact_mod_cast count)

end BoundedMBL.RepairedBlockSpectrum
