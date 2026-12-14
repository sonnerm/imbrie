import imbrie.QRCol0Roster
import imbrie.I1ZRoster
import imbrie.I1YRoster

set_option autoImplicit false

noncomputable section

namespace QATests

open ImbrieModel
open Birth.Geometry (Ival)
open I1ZRoster I1YRoster QRCol0

variable {L : ℕ} {μ : ℤ → Bool}

theorem hull_prepend (a : ℤ) (T : ℕ) :
    (Ival.point a).hull ⟨a+1,T⟩ = ⟨a,T+1⟩ := by
  unfold Ival.hull
  rw [QULa.point_lo,QULa.point_hi]
  change Ival.ofEnds (min a (a+1)) (max a (a+1+T)) = _
  rw [min_eq_left (by omega),max_eq_right (by omega)]
  unfold Ival.ofEnds
  rw [show (a+1+(T:ℤ)-a).toNat = T+1 by omega]

theorem hull_repeat {a b : ℤ} {T : ℕ} (hl : a ≤ b) (hr : b ≤ a + T) :
    (Ival.point b).hull ⟨a,T⟩ = ⟨a,T⟩ := by
  unfold Ival.hull
  rw [QULa.point_lo,QULa.point_hi]
  change Ival.ofEnds (min b a) (max b (a+T)) = _
  rw [min_eq_right hl,max_eq_right hr]
  unfold Ival.ofEnds
  rw [show (a+(T:ℤ)-a).toNat = T by omega]

theorem grow_word {gs xs : List (RT L)} {V U J : Ival} {n : ℕ}
    (hx : ∃ x ∈ rLayer gs xs n, Live V (n+1) x)
    (hg : ∃ g ∈ gs, Live U 1 g) (hj : rJoins U V = true) (he : U.hull V = J) :
    ∃ y ∈ rLayer gs xs (n+1), Live J (n+1+1) y := by
  obtain ⟨x,hx,hv,hd,hw⟩ := hx
  obtain ⟨g,hg,hu,hf,hz⟩ := hg
  refine ⟨rBracket g x,bracket_mem_layer hg hx ?_,?_,?_,?_⟩
  · rwa [hu,hv]
  · exact (congrArg₂ Ival.hull hu hv).trans he
  · change g.deg + x.deg = _
    omega
  · change 0 < 2 * g.wt * x.wt
    positivity

/-- Start at the unique soft site, extending by hard leaves from
either end of the visit. -/
theorem seed_layer {gs xs : List (RT L)} {c : ℤ}
    (hseed : ∃ z ∈ xs, Live (Ival.point c) 1 z) (T : ℕ) (a : ℤ)
    (hl : a ≤ c) (hr : c ≤ a + T)
    (hg : ∀ y : ℤ, a ≤ y → y ≤ a+T → y ≠ c → ∃ z ∈ gs, Live (Ival.point y) 1 z) :
    ∃ z ∈ rLayer gs xs T, Live (⟨a,T⟩ : Ival) (T+1) z := by
  induction T generalizing a with
  | zero =>
    have e : a = c := by omega
    subst a
    exact hseed
  | succ T ih =>
    by_cases h : a = c
    · refine grow_word (ih a hl (by omega) (fun y u v => hg y u (by omega)))
        (hg (a+T+1) (by omega) (by omega) (by omega)) (joins_of_point_right _ (by omega) le_rfl)
        hull_point_left
    · refine grow_word (ih (a+1) (by omega) (by omega) (fun y u v => hg y (by omega) (by omega)))
        (hg a le_rfl (by omega) h) ?_ (hull_prepend a T)
      simp only [rJoins,QULa.point_lo,QULa.point_hi,decide_eq_true_eq]
      change a ≤ a + 1 + (T:ℤ) + 1 ∧ a + 1 ≤ a + 1
      omega


theorem seed_padded {gs xs : List (RT L)} {c : ℤ}
    (hseed : ∃ z ∈ xs, Live (Ival.point c) 1 z) (T : ℕ) (a : ℤ) (hT : 0 < T)
    (hl : a ≤ c) (hr : c ≤ a + T)
    (hg : ∀ y : ℤ, a ≤ y → y ≤ a+T → y ≠ c → ∃ z ∈ gs, Live (Ival.point y) 1 z)
    (n : ℕ) (hn : T ≤ n) :
    ∃ z ∈ rLayer gs xs n, Live (⟨a,T⟩ : Ival) (n+1) z := by
  obtain ⟨b,hb,hb',hbc⟩ : ∃ b : ℤ, a ≤ b ∧ b ≤ a+T ∧ b ≠ c := by
    by_cases h : a = c
    · exact ⟨a+1,by omega,by omega,by omega⟩
    · exact ⟨a,le_rfl,by omega,h⟩
  induction n,hn using Nat.le_induction with
  | base => exact seed_layer hseed T a hl hr hg
  | succ n _ ih =>
    exact grow_word ih (hg b hb hb' hbc) (joins_of_point_right _ hb (by omega)) (hull_repeat hb hb')

/-- A buffered visit with exactly one soft letter has a live pending
entry at every grade at least the visit length, once it contains a
second site. The origin is the buffered soft letter alone. -/
theorem seed_word (c : Fin L) (T : ℕ) (a : ℤ) (hT : 0 < T)
    (ha : 0 ≤ a) (hb : a+T < (L:ℤ)) (hl : a ≤ c.val) (hr : (c.val:ℤ) ≤ a + T)
    (hg : ∀ y : ℤ, a ≤ y → y ≤ a+T → y ≠ c.val → μ (0+y) = true)
    {d : ℕ} (hd : T+1 ≤ d) :
    ∃ z ∈ rLayer (yGens 1 (rInitial μ 0 L)) [rLeaf c] (d-1), Live (⟨a,T⟩ : Ival) d z := by
  have hs : ∃ z ∈ [rLeaf c], Live (Ival.point c.val) 1 z :=
    ⟨rLeaf c,List.mem_singleton_self _,leaf_live c⟩
  have hleaf (y : ℤ) (hl' : a ≤ y) (hr' : y ≤ a+T) (hne : y ≠ c.val) :
      ∃ z ∈ yGens 1 (rInitial μ 0 L), Live (Ival.point y) 1 z :=
    gens1_of_hard (a := y) (b := y) (by omega) (by omega)
      (fun v h₁ h₂ => hg v (by omega) (by omega) (by omega)) y le_rfl le_rfl
  have h := seed_padded hs T a hT hl hr hleaf (d-1) (by omega)
  rw [show d-1+1 = d by omega] at h
  exact h


/-- At stage one the soft leaf carries the whole bracket family.
The depth-zero rotation preserves every such entry at later stages. -/
theorem seed_family (c : Fin L) (hc : μ c.val = false) (T : ℕ) (a : ℤ) (hT : 0 < T)
    (ha : 0 ≤ a) (hb : a+T < (L:ℤ)) (hl : a ≤ c.val) (hr : (c.val:ℤ) ≤ a + T)
    (hg : ∀ y : ℤ, a ≤ y → y ≤ a+T → y ≠ c.val → μ (0+y) = true)
    {d : ℕ} (hd : T+1 ≤ d) (N k : ℕ) (hk : 1 ≤ k) :
    ∃ p ∈ yPrun N μ 0 L k, p.seed = rLeaf c ∧
      ∃ i, Live (⟨a,T⟩ : Ival) d (p.fam.term i) := by
  induction k,hk using Nat.le_induction with
  | base =>
    let p : ROrig L := ⟨0,rLeaf c,RFam.ofList [rLeaf c]⟩
    have hp : p ∈ rPinit μ 0 L := by
      refine List.mem_map.mpr ⟨rLeaf c,List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨c,rfl⟩,?_⟩,rfl⟩
      change (!μ (0+(c.val:ℤ))) = true
      rw [zero_add,hc]; rfl
    let gs := yGens 1 (rInitial μ 0 L)
    let p' : ROrig L := {p with fam := p.fam.rotate gs}
    obtain ⟨z,hz,hv,hdeg,hwt⟩ := seed_word c T a hT ha hb hl hr hg hd
    obtain ⟨i,hi⟩ := List.get_of_mem hz
    refine ⟨p',List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩),rfl,⟨⟨0,by simp⟩,d-1,i⟩,?_⟩
    change Live _ d (rScale (((d-1).factorial:ℚ)⁻¹)
      ((rLayer (yGens 1 (rInitial μ 0 L)) [rLeaf c] (d-1)).get i))
    rw [hi]
    exact ⟨hv,hdeg,by change 0 < _ * z.wt; positivity⟩
  | succ k _ ih =>
    obtain ⟨p,hp,he,i,hx⟩ := ih
    let gs := yGens (k+1) (yRun N μ 0 L k)
    let p' : ROrig L := {p with fam := p.fam.rotate gs}
    refine ⟨p',List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩),he,⟨i,0,⟨0,by simp [rLayer]⟩⟩,?_⟩
    change Live _ d (rScale (((0:ℕ).factorial:ℚ)⁻¹)
      ((rLayer gs [p.fam.term i] 0).get ⟨0,by simp [rLayer]⟩))
    simp only [rLayer,List.get_eq_getElem,List.getElem_cons_zero,Nat.factorial_zero,Nat.cast_one,
      inv_one,rScale,one_mul]
    exact hx

end QATests
