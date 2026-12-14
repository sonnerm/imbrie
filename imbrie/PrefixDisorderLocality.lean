import imbrie.PrefixInventoryDefs
import imbrie.PrefixResidual

/-! Coordinate locality for corresponding occurrences at two samples under one frozen mask. -/
noncomputable section
open MBL
open scoped Classical
namespace ImbrieModel.Prefix.Inventory
open Birth.Geometry (Ival)
open Birth.Records (AgreeOn)
open Birth.Stage (Numerics Cutoff)
variable {L : ℕ} {b : Bool}

def box (o : ℤ) (I : Ival) : Ival := ⟨o + I.lo, I.span⟩

theorem restrict_agreement {I J : Ival} (inc : I ≤ J) {o : ℤ} {ω ω' : Disorder}
    (h : AgreeOn (box o J) ω ω') : AgreeOn (box o I) ω ω' := by
  obtain ⟨a,b⟩ := inc
  unfold AgreeOn at *
  simp only [Ival.Mem,Ival.hi,box] at *
  exact ⟨fun z hz => h.1 z ⟨by omega,by omega⟩,fun z hl hr => h.2 z (by omega) (by omega)⟩

theorem gap_agrees (o : ℤ) (ω ω' : Disorder) (x : Regular L)
    (h : AgreeOn (box o x.visit) ω ω') (s : Config L) : gap ω o x s = gap ω' o x s := by
  unfold gap bareEnergy
  rw [add_sub_add_comm,add_sub_add_comm (∑ i : Fin L, field ω' _ * _) _ _ _,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : x.visit.Mem i.val
    · rw [(h.1 (o+i.val) (by simpa [Ival.Mem,Ival.hi,box,add_assoc] using hi)).1]
    · simp [x.inside i hi]
  · apply Finset.sum_congr rfl
    intro k _
    by_cases hk : (box o x.visit).lo-1 ≤ o+k.val-1 ∧ o+k.val-1 ≤ (box o x.visit).hi
    · rw [h.2 _ hk.1 hk.2]
    · have left : leftSpin s k = leftSpin (s+x.flip) k := by
        induction k using Fin.cases with
        | zero => rfl
        | succ i =>
          have hi : ¬ x.visit.Mem i.val := by
            simp only [box,Ival.Mem,Ival.hi,Fin.val_succ,Nat.cast_add,Nat.cast_one] at *
            omega
          simp [leftSpin,x.inside i hi]
      have right : rightSpin s k = rightSpin (s+x.flip) k := by
        induction k using Fin.lastCases with
        | last => simp [rightSpin]
        | cast i =>
          have hi : ¬ x.visit.Mem i.val := by
            simp only [box,Ival.Mem,Ival.hi,Fin.val_castSucc] at *
            omega
          simp [rightSpin,x.inside i hi]
      rw [left,right]
      simp

theorem radius_agrees (I : Ival) {ω ω' : Disorder} (h : AgreeOn I ω ω') :
    Birth.Records.radius I ω = Birth.Records.radius I ω' := by
  unfold Birth.Records.radius
  congr 2
  · apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨a,b⟩ := h.1 z (Finset.mem_Icc.mp hz)
    rw [a,b]
  · apply Finset.sum_congr rfl
    intro z hz
    rw [h.2 z (Finset.mem_Icc.mp hz).1 (Finset.mem_Icc.mp hz).2]

structure Local (o : ℤ) (ω ω' : Disorder) (x y : Term L b) : Prop where
  degree : x.degree = y.degree
  visit : x.visit = y.visit
  flip : x.flip = y.flip
  eq_of_agree : AgreeOn (box o x.visit) ω ω' → x = y

variable {o : ℤ} {ω ω' : Disorder}

theorem local_leaf (γ : ℝ) (i : Fin L) :
    Local o ω ω' (leaf γ ω o i) (leaf γ ω' o i) := by
  refine ⟨rfl,rfl,rfl,fun h => ?_⟩
  have ha := (h.1 (o+i.val) (by simp [box,leaf,Ival.Mem,Ival.point,Ival.hi])).2
  simp [leaf,ha]

theorem local_map {c : Bool} {x y : Term L b} (h : Local o ω ω' x y)
    (f : Term L b → Term L c)
    (hd : ∀ z, (f z).degree = z.degree) (hv : ∀ z, (f z).visit = z.visit)
    (hf : ∀ z, (f z).flip = z.flip) : Local o ω ω' (f x) (f y) :=
  ⟨by simp [hd,h.degree],by simp [hv,h.visit],by simp [hf,h.flip],
   fun ha => congrArg f (h.eq_of_agree ((hv x) ▸ ha))⟩

theorem local_invert {x y : Regular L} (h : Local o ω ω' x y) (χ : Cutoff) (n : Numerics) :
    Local o ω ω' (invert χ n ω o x) (invert χ n ω' o y) := by
  refine ⟨h.degree,h.visit,h.flip,fun ha => ?_⟩
  change AgreeOn (box o x.visit) ω ω' at ha
  obtain rfl := h.eq_of_agree ha
  have r := radius_agrees _ ha
  have g := fun s => gap_agrees o ω ω' x ha s
  change Birth.Records.radius ⟨o+x.visit.lo,x.visit.span⟩ ω = _ at r
  simp [invert,cutoff,r,g,box]

theorem local_bracket {g g' : Generator L} {x y : Regular L}
    (hg : Local o ω ω' g g') (hx : Local o ω ω' x y) :
    Local o ω ω' (bracket g x) (bracket g' y) := by
  refine ⟨congrArg₂ Nat.add hg.degree hx.degree,congrArg₂ Ival.hull hg.visit hx.visit,
    congrArg₂ (·+·) hg.flip hx.flip,fun ha => ?_⟩
  exact congrArg₂ bracket (hg.eq_of_agree (restrict_agreement (Ival.left_le_hull ..) ha))
    (hx.eq_of_agree (restrict_agreement (Ival.right_le_hull ..) ha))

private theorem pairAppend {α β} {R : α → β → Prop} {l l' r r'} (a : List.Forall₂ R l l')
    (b : List.Forall₂ R r r') : List.Forall₂ R (l++r) (l'++r') := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h ih

private theorem pairFlat {α β σ τ} {R : α → β → Prop} {S : σ → τ → Prop} {f g} {xs ys}
    (h : List.Forall₂ R xs ys) (step : ∀ x y, R x y → List.Forall₂ S (f x) (g y)) :
    List.Forall₂ S (xs.flatMap f) (ys.flatMap g) := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact pairAppend (step _ _ hr) ih

private theorem pairMap {α β σ τ} {R : α → β → Prop} {S : σ → τ → Prop} {f g} {xs ys}
    (h : List.Forall₂ R xs ys) (step : ∀ x y, R x y → S (f x) (g y)) :
    List.Forall₂ S (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (step _ _ hr) ih

private theorem pairFilter {α} {R : α → α → Prop} {xs ys} (h : List.Forall₂ R xs ys)
    (f : α → Bool) (hf : ∀ x y, R x y → f x = f y) :
    List.Forall₂ R (xs.filter f) (ys.filter f) := by
  induction h with
  | nil => exact .nil
  | @cons x y _ _ hr _ ih =>
    cases e : f y <;> simp [hf x y hr,e,ih,hr]

theorem local_layer {gs gs' : List (Generator L)} {xs ys : List (Regular L)}
    (G : List.Forall₂ (Local o ω ω') gs gs') (X : List.Forall₂ (Local o ω ω') xs ys) (p : ℕ) :
    List.Forall₂ (Local o ω ω') (layer gs xs p) (layer gs' ys p) := by
  induction p with
  | zero => exact X
  | succ p ih =>
    apply pairFlat G
    intro g g' hg
    apply pairFlat ih
    intro x y hx
    change List.Forall₂ _ (if Joins g.visit x.visit then [_] else []) (if Joins g'.visit y.visit then [_] else [])
    rw [hg.visit,hx.visit]
    split
    · exact .cons (local_bracket hg hx) .nil
    · exact .nil

theorem local_correction {gs gs' : List (Generator L)} {xs ys us vs : List (Regular L)}
    (G : List.Forall₂ (Local o ω ω') gs gs') (X : List.Forall₂ (Local o ω ω') xs ys)
    (U : List.Forall₂ (Local o ω ω') us vs) (k : ℕ) :
    List.Forall₂ (Local o ω ω') (correction gs xs us k) (correction gs' ys vs k) :=
  pairAppend (pairMap (local_layer G X _) fun _ _ h => local_map h _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (pairMap (local_layer G U _) fun _ _ h => local_map h _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))

theorem run_local (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω ω' : Disorder) (o : ℤ) (L k : ℕ) :
    let s := run χ n N mask γ ω o L k
    let t := run χ n N mask γ ω' o L k
    List.Forall₂ (Local o ω ω') s.diagonal t.diagonal ∧ List.Forall₂ (Local o ω ω') s.regular t.regular := by
  induction k with
  | zero =>
    refine ⟨.nil,?_⟩
    apply pairFilter (f := fun x : Regular L => mask (o+x.visit.lo))
    · apply List.forall₂_of_length_eq_of_get
      · simp [leaves]
      · intro i h₁ h₂
        simpa [leaves] using (local_leaf (ω := ω) (ω' := ω') (o := o) γ (⟨i,by simpa [leaves] using h₁⟩ : Fin L))
    · intro _ _ h
      rw [h.visit]
  | succ k ih =>
    obtain ⟨D,V⟩ := ih
    have C := pairFilter V (select (k+1)) (fun _ _ h => by simp [select,h.degree])
    have K := pairFilter V (fun x => !select (k+1) x) (fun _ _ h => by simp [select,h.degree])
    have dm := pairMap C (fun _ _ h => local_map h diagonalPart (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    have off := pairMap C (fun _ _ h => local_map h offPart (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    have G := pairMap off (fun _ _ h => local_invert h χ n)
    have ds := pairAppend D dm
    refine ⟨ds,pairAppend K ?_⟩
    apply pairFlat (show List.Forall₂ Eq (List.range N) (List.range N) by simp)
    rintro p _ rfl
    exact local_correction G off (pairAppend ds K) p

/-- Every fresh layer, including layers stored in the series, compared across the two samples. -/
theorem run_fresh_local (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω ω' : Disorder) (o : ℤ) (L k p : ℕ) :
    let words (u : Disorder) :=
      let s := run χ n N mask γ u o L k
      let chosen := s.regular.filter (select (k+1))
      correction (generators χ n u o (k+1) s) (chosen.map offPart)
        ((s.diagonal ++ chosen.map diagonalPart) ++ s.regular.filter fun x => !select (k+1) x) p
    List.Forall₂ (Local o ω ω') (words ω) (words ω') := by
  obtain ⟨D,V⟩ := run_local χ n N mask γ ω ω' o L k
  have C := pairFilter V (select (k+1)) (fun _ _ h => by simp [select,h.degree])
  have K := pairFilter V (fun x => !select (k+1) x) (fun _ _ h => by simp [select,h.degree])
  have dm := pairMap C (fun _ _ h => local_map h diagonalPart (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
  have off := pairMap C (fun _ _ h => local_map h offPart (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
  exact local_correction (pairMap off fun _ _ h => local_invert h χ n) off (pairAppend (pairAppend D dm) K) p

/-- Current transported matrices may read a larger interval than the source or raw residual. -/
structure OriginLocal (o : ℤ) (ω ω' : Disorder) (p q : Origin L) : Prop where
  born : p.born = q.born
  source : Local o ω ω' p.source q.source
  raw : AgreeOn (box o p.source.visit) ω ω' → p.residual = q.residual

theorem local_residual {x y : Regular L} (h : Local o ω ω' x y) (χ : Cutoff) (n : Numerics) :
    Local o ω ω' (residual χ n ω o x) (residual χ n ω' o y) := by
  refine ⟨h.degree,h.visit,h.flip,fun ha => ?_⟩
  change AgreeOn (box o x.visit) ω ω' at ha
  have hi := (local_invert h χ n).eq_of_agree ha
  obtain rfl := h.eq_of_agree ha
  have hg := fun s => gap_agrees o ω ω' x ha s
  simp [residual,hg,hi]

theorem run_origins_local (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω ω' : Disorder) (o : ℤ) (L k : ℕ) :
    List.Forall₂ (OriginLocal o ω ω') (run χ n N mask γ ω o L k).pending
      (run χ n N mask γ ω' o L k).pending := by
  induction k with
  | zero =>
    apply pairMap
    · apply pairFilter (f := fun x : Regular L => !mask (o+x.visit.lo)) (R := Local o ω ω')
      · apply List.forall₂_of_length_eq_of_get
        · simp [leaves]
        · intro i h₁ h₂
          simpa [leaves] using (local_leaf (ω := ω) (ω' := ω') (o := o) γ (⟨i,by simpa [leaves] using h₁⟩ : Fin L))
      · intro _ _ h
        rw [h.visit]
    · intro x y h
      exact ⟨rfl,h,fun ha => congrArg Term.value (h.eq_of_agree ha)⟩
  | succ k ih =>
    obtain ⟨_,V⟩ := run_local χ n N mask γ ω ω' o L k
    have C := pairFilter V (select (k+1)) (fun _ _ h => by simp [select,h.degree])
    have off := pairMap C (fun _ _ h => local_map h offPart (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    apply pairAppend
    · exact pairMap ih fun _ _ h => ⟨h.born,h.source,h.raw⟩
    · apply pairMap off
      intro x y h
      refine ⟨rfl,h,fun ha => ?_⟩
      have eq := congrArg Term.value ((local_residual h χ n).eq_of_agree ha)
      simpa only [fresh,residual_value] using eq

end ImbrieModel.Prefix.Inventory
