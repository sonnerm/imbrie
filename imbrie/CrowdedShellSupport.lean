import imbrie.CrowdedLocal
import imbrie.RecordStageContexts

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.CrowdedRun
open RecordStage RecordStage.Principal
open Birth.Geometry (Ival)
open Birth.Records (Record)
variable {L : ℕ}

def Region (p : Principal L) (l r : ℕ) (k : Key p.Idx) := (p.triad l r k).supp.ival

theorem roster_key (p : Principal L) {l r : ℕ} {k : Key p.Idx} (h : (l,r,k) ∈ p.roster) :
    k ∈ allKeys p.Idx l r ∧ p.included l r k := by
  obtain ⟨i,_,rest⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp rest
  obtain ⟨a,ha,e⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
  exact ⟨(List.mem_filter.mp ha).1,of_decide_eq_true (List.mem_filter.mp ha).2⟩

theorem extent (p : Principal L) {l r : ℕ} {k : Key p.Idx} (h : (l,r,k) ∈ p.roster) :
    (Region p l r k).lo ≤ p.inner.lo-l ∧ p.inner.hi+r ≤ (Region p l r k).hi := by
  obtain ⟨all,inc⟩ := roster_key p h
  have shape : (match k with
    | .base => l=0 ∧ r=0 | .left _ => r=0 | .right _ => l=0 | _ => True) := by
    cases l <;> cases r <;> cases k <;> first | trivial | (simp [allKeys] at all)
  cases k with
  | base => obtain ⟨rfl,rfl⟩ := shape; change p.inner.lo ≤ p.inner.lo-0 ∧ p.inner.hi+0 ≤ p.inner.hi; simp
  | left i =>
    change r = 0 at shape
    have u := Ival.left_le_hull p.inner (p.atom i).supp.ival
    have v := Ival.right_le_hull p.inner (p.atom i).supp.ival
    refine ⟨v.1.trans inc.1,?_⟩
    change p.inner.hi+r ≤ (p.inner.hull (p.atom i).supp.ival).hi
    simpa [shape] using u.2
  | right i =>
    change l = 0 at shape
    have u := Ival.left_le_hull p.inner (p.atom i).supp.ival
    have v := Ival.right_le_hull p.inner (p.atom i).supp.ival
    refine ⟨?_,inc.2.trans v.2⟩
    change (p.inner.hull (p.atom i).supp.ival).lo ≤ p.inner.lo-l
    simpa [shape] using u.1
  | both i =>
    have v := Ival.right_le_hull p.inner (p.atom i).supp.ival
    exact ⟨v.1.trans inc.1.1,inc.2.2.trans v.2⟩
  | pair i j =>
    let I := p.inner.hull (p.atom i).supp.ival
    have v := Ival.right_le_hull I (p.atom j).supp.ival
    have u := Ival.le_trans' (Ival.right_le_hull p.inner (p.atom i).supp.ival) (Ival.left_le_hull I (p.atom j).supp.ival)
    exact ⟨v.1.trans inc.2.1,inc.1.2.trans u.2⟩

theorem shell_support (p : Principal L) (w : Disorder) {l r : ℕ} {k : Key p.Idx}
    (hk : (l,r,k) ∈ p.roster)
    (src : MFI.SupportedOn (p.inner.chainSites p.o L) (p.source.expr w)) :
    MFI.SupportedOn ((Region p l r k).chainSites p.o L) ((p.triad l r k).expr w) := by
  let S := (Region p l r k).chainSites p.o L
  obtain ⟨hl,hr⟩ := extent p hk
  have mem (i : Fin L) (a b : ℕ) (ha : a ≤ l) (hb : b ≤ r) (hm : p.keep a b i) : i ∈ S := by
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    obtain ⟨u,v⟩ := hm
    constructor <;> omega
  have sub : p.inner.chainSites p.o L ⊆ S := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    apply mem i 0 0 (by omega) (by omega)
    simpa [keep,Ival.Mem] using h
  have so : MFI.SupportedOn S (p.O.expr w) := (src.sub (diagonal_supported src)).mono sub
  have lab (s w' : Config L) (a b : ℕ) (ha : a ≤ l) (hb : b ≤ r) :
      p.labels a b (splice S s w') = p.labels a b s := by
    funext i
    by_cases h : p.keep a b i
    · have hi := mem i a b ha hb h
      change (if p.keep a b i then splice S s w' i else 0) = (if p.keep a b i then s i else 0)
      simp [h,splice,hi]
    · change (if p.keep a b i then _ else 0) = (if p.keep a b i then _ else 0)
      rw [ite_eq_right h,ite_eq_right h]
  have cor (s t w' : Config L) :
      p.corners w (splice S s w') (splice S t w') l r = p.corners w s t l r := by
    funext i
    simp only [corners,gap,lab _ _ _ _ (Nat.sub_le ..) (Nat.sub_le ..),
      lab _ _ _ _ (Nat.le_refl _) (Nat.sub_le ..),lab _ _ _ _ (Nat.sub_le ..) (Nat.le_refl _),
      lab _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)]
  have scalar (s t w' : Config L) : p.multiplier w (splice S s w') (splice S t w') l r k =
      p.multiplier w s t l r k := by
    simp only [multiplier,cor,bare,lab _ _ 0 0 (by omega) (by omega)]
  have raw : Entries S (p.raw l r k w) := by
    refine ⟨fun s t fail => ?_,fun s t eq v => ?_⟩
    · simp [Principal.raw,(entries_of_support so).zero s t fail]
    · simp [Principal.raw,scalar,(entries_of_support so).splice s t eq v]
  apply Entries.support
  constructor
  · intro s t fail
    have rev : ¬∀ i ∉ S, t i = s i := fun h => fail (fun i hi => (h i hi).symm)
    change ((2:ℂ)⁻¹ • ((p.raw l r k w)-star (p.raw l r k w))) s t = _
    simp [raw.zero s t fail,raw.zero t s rev,Matrix.star_apply]
  · intro s t eq v
    let X := p.raw l r k w
    change ((2:ℂ)⁻¹ • (X-star X)) (splice S s v) (splice S t v) = ((2:ℂ)⁻¹ • (X-star X)) s t
    simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.star_apply,X,
      raw.splice s t eq v,raw.splice t s (fun i hi => (eq i hi).symm) v]

end ImbrieModel.CrowdedRun
