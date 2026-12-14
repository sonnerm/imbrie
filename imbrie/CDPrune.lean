import imbrie.CDTree

noncomputable section
namespace ImbrieModel.CD
namespace Tree
variable {ι : Type*} [DecidableEq ι]

/-- The physical data seen by parent rules, excluding the stored requirement. -/
structure Same (a b : Object) : Prop where
  lo : a.lo = b.lo
  hi : a.hi = b.hi
  mass : a.mass = b.mass
  wait : a.wait = b.wait

def Contains (a b : Object) : Prop := a.lo ≤ b.lo ∧ b.hi ≤ a.hi

def Drop (a b : Object) : Prop := Contains a b ∧ a.wait = true ∧ b.mass ≤ a.mass

theorem same_refl (a : Object) : Same a a := ⟨rfl,rfl,rfl,rfl⟩

private theorem join_mass_eq (a b : Object) :
    (a.join b).mass = max (a.join b).len (max a.mass b.mass) := by
  have hla : a.len ≤ (a.join b).len :=
    Int.toNat_le_toNat (Int.add_le_add_right (Int.sub_le_sub (le_max_left a.hi b.hi) (min_le_left a.lo b.lo)) 1)
  have hlb : b.len ≤ (a.join b).len :=
    Int.toNat_le_toNat (Int.add_le_add_right (Int.sub_le_sub (le_max_right a.hi b.hi) (min_le_right a.lo b.lo)) 1)
  apply le_antisymm
  · exact max_le (le_max_left ..)
      ((max_le_max (le_max_right ..) (le_max_right ..)).trans (le_max_right ..))
  · refine max_le (le_max_left ..) (max_le ?_ ?_)
    · exact max_le (hla.trans (le_max_left ..)) ((le_max_left ..).trans (le_max_right ..))
    · exact max_le (hlb.trans (le_max_left ..)) ((le_max_right ..).trans (le_max_right ..))

theorem same_join {a b c d : Object} (h : Same a c) (k : Same b d) :
    Same (a.join b) (c.join d) := by
  refine ⟨by simp [Object.join,h.lo,k.lo], by simp [Object.join,h.hi,k.hi], ?_, rfl⟩
  rw [join_mass_eq, join_mass_eq, h.mass, k.mass]
  simp only [Object.len, Object.join, h.lo, h.hi, k.lo, k.hi]

private theorem same_drop {a b : Object} (h : Drop a b) : Same a (a.join b) := by
  obtain ⟨⟨hl,hh⟩, hw, hm⟩ := h
  refine ⟨by simp [Object.join, min_eq_left hl], by simp [Object.join, max_eq_left hh], ?_, by simpa [Object.join] using hw⟩
  rw [join_mass_eq, max_eq_left hm]
  have hlen : (a.join b).len = a.len := by
    simp only [Object.len, Object.join, min_eq_left hl, max_eq_left hh]
  rw [hlen]
  exact (max_eq_right (le_max_left a.len a.req)).symm

theorem legal_same {g : Geometry} {a b c d : Object} (h : Same a c) (k : Same b d)
    (v : Object.Legal g c d) : Object.Legal g a b := by
  have gap : a.gap b = c.gap d := by simp [Object.gap, PR.gapI, h.lo, h.hi, k.lo, k.hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [h.wait,k.wait] using v.waiting
  · simpa [gap,h.mass,k.mass] using v.gap_le
  · simpa [h.wait,h.mass,k.mass] using v.mixed_left
  · simpa [k.wait,h.mass,k.mass] using v.mixed_right

local instance (a b : Object) : Decidable (Drop a b) := Classical.propDecidable _

/-- Prune children first, retaining only a waiting containing child of at least
the other child's mass. -/
def prune : Tree ι → Tree ι
  | .tip t => .tip t
  | .birth out t => .birth out (prune t)
  | .join a b =>
    let a' := prune a
    let b' := prune b
    if Drop a'.obj b'.obj then a'
    else if Drop b'.obj a'.obj then b'
    else .join a' b'

/-- Every retained join has eliminated both redundant containment cases. -/
def Reduced : Tree ι → Prop
  | .tip _ => True
  | .birth _ t => Reduced t
  | .join a b => Reduced a ∧ Reduced b ∧ ¬ Drop a.obj b.obj ∧ ¬ Drop b.obj a.obj

/-- Leaf predicates are inherited by every retained copy. -/
def AllTips (q : Tip ι → Prop) : Tree ι → Prop
  | .tip t => q t
  | .birth _ t => AllTips q t
  | .join a b => AllTips q a ∧ AllTips q b

private theorem prune_spec (g : Geometry) (t : Tree ι) (v : t.Valid g) :
    (prune t).Valid g ∧ Same (prune t).obj t.obj ∧ (prune t).ids ⊆ t.ids ∧
      Reduced (prune t) := by
  induction v with
  | tip t p size =>
    simp only [prune, obj, ids, Reduced]
    exact ⟨.tip t p size, same_refl _, Finset.Subset.rfl, trivial⟩
  | @birth t out base w proc lo hi elig grow ih =>
    obtain ⟨vb,hb,sub,red⟩ := ih
    refine ⟨?_, same_refl _, sub, red⟩
    apply Valid.birth vb
    · simpa [hb.wait] using w
    · exact proc
    · simpa [hb.lo] using lo
    · simpa [hb.hi] using hi
    · simpa [hb.mass] using elig
    · simpa [hb.mass] using grow
  | @join a b va vb disj legal ia ib =>
    obtain ⟨va',ha,sa,ra⟩ := ia
    obtain ⟨vb',hb,sb,rb⟩ := ib
    have hd : Disjoint (prune a).ids (prune b).ids := disj.mono sa sb
    have vl : Object.Legal g (prune a).obj (prune b).obj := legal_same ha hb legal
    have hj := same_join ha hb
    simp only [prune]
    split
    next h =>
      refine ⟨va', ?_, sa.trans Finset.subset_union_left, ra⟩
      have hh := same_drop h
      exact ⟨hh.lo.trans hj.lo, hh.hi.trans hj.hi, hh.mass.trans hj.mass, hh.wait.trans hj.wait⟩
    next h =>
      split
      next k =>
        refine ⟨vb', ?_, sb.trans Finset.subset_union_right, rb⟩
        have hh := same_drop k
        rw [Object.join_comm] at hh
        exact ⟨hh.lo.trans hj.lo, hh.hi.trans hj.hi, hh.mass.trans hj.mass, hh.wait.trans hj.wait⟩
      next k =>
        exact ⟨Valid.join va' vb' hd vl, hj, Finset.union_subset_union sa sb, ⟨ra,rb,h,k⟩⟩

theorem prune_valid {g : Geometry} {t : Tree ι} (v : t.Valid g) : (prune t).Valid g :=
  (prune_spec g t v).1

theorem prune_same {g : Geometry} {t : Tree ι} (v : t.Valid g) : Same (prune t).obj t.obj :=
  (prune_spec g t v).2.1

theorem prune_reduced {g : Geometry} {t : Tree ι} (v : t.Valid g) : Reduced (prune t) :=
  (prune_spec g t v).2.2.2

end Tree
end ImbrieModel.CD
