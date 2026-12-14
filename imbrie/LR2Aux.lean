import imbrie.LR2AuxC
import imbrie.LRDefs
import imbrie.I1RLDefs
import imbrie.I1ZRoster
import imbrie.I1YRoster
import imbrie.I1ZDefs
import imbrie.I1YDefs

/-! # LR2Aux · start locality in the mask on `Q` (item LR2)

Round LR, item LR2 (log `LR_LR2_log.md`). **Result: the margin is `r = 0`, and every `r` works**
(`startReach_of : StartReach P P' r` for all `r`, given `SB.K P = SB.K P'`).

Every name of the canonical start `FC.fstartY` has metadata that are functions of a roster term `t` (for a
pending name, of the term and its origin's record), and its support contains the one-site buffer
`buf t.visit` (a nonempty set of sites). The window test `vQ L Q t` ("the visit lies in `Q`, the ends of
`Λ` counting as open") is hull-closed, and a term whose buffer is a nonempty subset of `Q ∩ Λ` passes it
(`vQ_of_buf`). The `vQ`-part of the prefix roster reads the mask only on the leaves in `Q`
(`LR2AuxB.rRes_yRun`); the families agree fiberwise on `vQ`-terms (`LR2AuxC`). Then each of the four kinds of
names lying in `K ⊆ Q` correspond by bijections preserving the term (`LR2AuxA.transport`), pending names
fiberwise over the origins, so that the origin map commutes.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.LR.LR2

open MBL ImbrieModel PX PX.SB I1RLDefs I1ZRoster I1YRoster I1ZDefs I1YDefs
open Birth.Geometry (Ival)
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## The window test -/

/-- **The window test**: the visit lies in `Q`, where `Q` reaches past an end of `Λ = [0, L-1]` the
test is open on that side. -/
def vQ (L : ℕ) (Q : PP.Iv) (x : RT L) : Bool :=
  decide ((Q.lo ≤ 0 ∨ Q.lo ≤ x.visit.lo) ∧ ((L : ℤ) - 1 ≤ Q.hi ∨ x.visit.hi ≤ Q.hi))

theorem hull_hi (I J : Ival) : (I.hull J).hi = max I.hi J.hi := by
  simp only [Ival.hull, Ival.ofEnds, Ival.hi]
  rw [min_def, max_def]
  split_ifs <;> omega

theorem hullOK_vQ (Q : PP.Iv) : HullOK (vQ L Q) where
  br g x := by
    have h1 : (rBracket g x).visit.lo = min g.visit.lo x.visit.lo := rfl
    have h2 : (rBracket g x).visit.hi = max g.visit.hi x.visit.hi := hull_hi _ _
    unfold vQ
    rw [h1, h2]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, le_min_iff, max_le_iff, or_and_left]
    exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => ⟨⟨a, c⟩, ⟨b, d⟩⟩, fun ⟨⟨a, c⟩, ⟨b, d⟩⟩ => ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩
  sc _ _ := rfl

theorem mem_buf {I : Ival} {i : Fin L} : i ∈ (buf I : Finset (Fin L)) ↔ I.lo ≤ (i.val : ℤ) + 1 ∧
    (i.val : ℤ) ≤ I.hi + 1 := by
  rw [buf, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- **A term whose buffer is a nonempty set of sites of `Q` passes the window test.** -/
theorem vQ_of_buf {Q : PP.Iv} {K : Finset (Fin L)} (hK : ∀ i ∈ K, Q.lo ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ Q.hi)
    {t : RT L} (hne : (buf t.visit : Finset (Fin L)).Nonempty) (hs : (buf t.visit : Finset (Fin L)) ⊆ K) :
    vQ L Q t = true := by
  obtain ⟨z, hz⟩ := hne
  rw [mem_buf] at hz
  have hlh : t.visit.lo ≤ t.visit.hi := by simp only [Ival.hi]; omega
  have hz1 := z.isLt
  have mk : ∀ m : ℤ, 0 ≤ m → m < L → t.visit.lo ≤ m + 1 → m ≤ t.visit.hi + 1 →
      Q.lo ≤ m ∧ m ≤ Q.hi := by
    intro m h0 h1 h2 h3
    have hm : (⟨m.toNat, by omega⟩ : Fin L) ∈ (buf t.visit : Finset (Fin L)) := by
      rw [mem_buf]
      simp only
      omega
    have := hK _ (hs hm)
    simp only at this
    omega
  unfold vQ
  refine decide_eq_true ⟨?_, ?_⟩
  · by_cases h : t.visit.lo ≤ 0
    · exact Or.inl (mk 0 le_rfl (by omega) (by omega) (by omega)).1
    · exact Or.inr (by have := mk (t.visit.lo - 1) (by omega) (by omega) (by omega) (by omega); omega)
  · by_cases h : (L : ℤ) - 1 ≤ t.visit.hi
    · exact Or.inl (mk ((L : ℤ) - 1) (by omega) (by omega) (by omega) (by omega)).2
    · exact Or.inr (by have := mk (t.visit.hi + 1) (by omega) (by omega) (by omega) (by omega); omega)

theorem buf_ne_of_keep {t : RT L} (h : KeepZ t) : (buf t.visit : Finset (Fin L)).Nonempty := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y, ?_⟩
  rw [mem_buf]
  have : t.visit.lo ≤ t.visit.hi := by simp only [Ival.hi]; omega
  omega

theorem rlo_mem_buf {t : RT L} (h : KeepZ t) : rlo t h ∈ (buf t.visit : Finset (Fin L)) := by
  obtain ⟨y, hy⟩ := h
  rw [mem_buf]
  have : t.visit.lo ≤ t.visit.hi := by simp only [Ival.hi]; omega
  simp only [rlo]
  omega

theorem rlo_congr {t t' : RT L} (e : t = t') (h : KeepZ t) (h' : KeepZ t') : rlo t h = rlo t' h' := by
  subst e; rfl

theorem leaves_mask {Q : PP.Iv} {o : ℤ} {μ μ' : ℤ → Bool} (hμ : MaskAgree L Q o μ μ') :
    ∀ x ∈ rLeaves L, vQ L Q x = true → μ (o + x.visit.lo) = μ' (o + x.visit.lo) := by
  intro x hx hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  have hv' := of_decide_eq_true hv
  have hi := i.isLt
  have e1 : (rLeaf i).visit.lo = (i.val : ℤ) := rfl
  have e2 : (rLeaf i).visit.hi = (i.val : ℤ) := by simp [rLeaf, Ival.point, Ival.hi]
  rw [e1, e2] at hv'
  rw [e1]
  exact hμ i (by omega) (by omega)

/-! ## The seeds lie in their families' visits -/

/-- The site `p` lies in the visit. -/
def Pt (p : ℤ) (t : RT L) : Prop := t.visit.lo ≤ p ∧ p ≤ t.visit.hi

theorem pt_layer {p : ℤ} {gs xs : List (RT L)} (hx : ∀ y ∈ xs, Pt p y) (m : ℕ) :
    ∀ w ∈ rLayer gs xs m, Pt p w := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    intro w hw
    obtain ⟨g, -, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨y, hy, hw⟩ := List.mem_flatMap.mp hw
    split at hw
    · obtain rfl := List.mem_singleton.mp hw
      obtain ⟨h1, h2⟩ := ih y hy
      refine ⟨?_, ?_⟩
      · show min g.visit.lo y.visit.lo ≤ p
        exact le_trans (min_le_right _ _) h1
      · show p ≤ (g.visit.hull y.visit).hi
        rw [hull_hi]
        exact le_trans h2 (le_max_right _ _)
    · simp at hw

theorem pt_famAt (N : ℕ) (μ : ℤ → Bool) (o : ℤ) (b : ℕ) (x : RT L) (k : ℕ) :
    ∀ a, Pt x.visit.lo ((famAt N μ o L b x k).term a) := by
  have hx : Pt x.visit.lo x := ⟨le_rfl, by simp only [Ival.hi]; omega⟩
  induction k with
  | zero =>
    rintro ⟨i, hi⟩
    have : i = 0 := by simpa [RFam.ofList] using hi
    subst this
    exact hx
  | succ k ih =>
    by_cases hb : b = k + 1
    · have e : famAt N μ o L b x (k + 1) = RFam.integral (yGens (k + 1) (yRun N μ o L k)) x := by
        simp [famAt, hb]
      rw [e]
      rintro ⟨m, j⟩
      exact pt_layer (fun y hy => by rw [List.mem_singleton.mp hy]; exact hx) m
        ((rLayer (yGens (k + 1) (yRun N μ o L k)) [x] m).get j) (List.get_mem _ j)
    · have e : famAt N μ o L b x (k + 1) =
          (famAt N μ o L b x k).rotate (yGens (k + 1) (yRun N μ o L k)) := by simp [famAt, hb]
      rw [e]
      rintro ⟨i, m, j⟩
      exact pt_layer (fun y hy => by rw [List.mem_singleton.mp hy]; exact ih i) m
        ((rLayer (yGens (k + 1) (yRun N μ o L k)) [(famAt N μ o L b x k).term i] m).get j)
        (List.get_mem _ j)

/-! ## The bijections -/

/-- A subtype of a sum, split. -/
def sumSub {A B : Type} (p : A ⊕ B → Prop) : {x // p x} ≃ {a // p (.inl a)} ⊕ {b // p (.inr b)} where
  toFun
    | ⟨.inl a, h⟩ => .inl ⟨a, h⟩
    | ⟨.inr b, h⟩ => .inr ⟨b, h⟩
  invFun
    | .inl a => ⟨.inl a.1, a.2⟩
    | .inr b => ⟨.inr b.1, b.2⟩
  left_inv := by rintro ⟨a | b, h⟩ <;> rfl
  right_inv := by rintro (a | b) <;> rfl

/-- The pending names of one origin that lie in `K`. -/
def FibT (os : List (ROrig L)) (K : Finset (Fin L)) (r : Fin os.length) : Type :=
  {a : (os.get r).fam.idx // KeepZ (os.get r).seed ∧ ((os.get r).fam.term a).wt ≠ 0 ∧
    (Partition.single L).phys (buf ((os.get r).fam.term a).visit) ⊆ K}

/-- **The pending names lying in `K`, sorted by their origin.** -/
def dPend (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (plus : Config L)
    (K : Finset (Fin L)) :
    PSub K (FC.fstartY P n μ ω o L plus) ≃
      Σ g : GSub K (FC.fstartY P n μ ω o L plus), FibT (yOrigs P μ o L) K g.1.1 where
  toFun q := ⟨PSub.orig q, ⟨q.1.1.2.1, q.1.1.2.2, q.1.2, (book_sub_pSupp _ q.1).trans q.2.1⟩⟩
  invFun x := ⟨⟨⟨x.1.1.1, ⟨x.2.1, x.2.2.1⟩⟩, x.2.2.2.1⟩,
    Finset.insert_subset (x.1.2.1 (rlo_mem_buf x.2.2.1))
      (Finset.union_subset (Finset.union_subset x.2.2.2.2 x.2.2.2.2) x.1.2.1), x.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Iso
variable {P P' : Params} {n n' : Numerics} {μ μ' : ℤ → Bool} {ω ω' : Disorder} {o : ℤ} {plus : Config L}
  {Q : PP.Iv} {K : Finset (Fin L)}
  (hK : ∀ i ∈ K, Q.lo ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ Q.hi)
  (hR : rRes (vQ L Q) (yOut P μ o L) = rRes (vQ L Q) (yOut P' μ' o L))
  (hkey : ((yOrigs P μ o L).map okey).filter (fun q => vQ L Q q.2) =
    ((yOrigs P' μ' o L).map okey).filter (fun q => vQ L Q q.2))
  (hfam : ∀ r r', okey ((yOrigs P' μ' o L).get r') = okey ((yOrigs P μ o L).get r) →
    FEq (fun t => vQ L Q t = true) ((yOrigs P μ o L).get r).fam.term ((yOrigs P' μ' o L).get r').fam.term)
  (hpt : ∀ r a, Pt ((yOrigs P μ o L).get r).seed.visit.lo (((yOrigs P μ o L).get r).fam.term a))
  (hpt' : ∀ r a, Pt ((yOrigs P' μ' o L).get r).seed.visit.lo (((yOrigs P' μ' o L).get r).fam.term a))

local notation "Y" => FC.fstartY P n μ ω o L plus
local notation "Y'" => FC.fstartY P' n' μ' ω' o L plus

/-! ### Atoms -/

def phiA (K : Finset (Fin L)) (t : RT L) : Prop :=
  ∃ h : KeepZ t, (Partition.single L).phys (buf t.visit) ∪
    kindSupp (AtomKind.pos t.deg (rlo t h) (t.wt : ℝ) (buf t.visit)) ⊆ K

include hK in
theorem phiA_v {t : RT L} (h : phiA K t) : vQ L Q t = true := by
  obtain ⟨hk, hs⟩ := h
  refine vQ_of_buf hK (buf_ne_of_keep hk) ?_
  intro i hi
  exact hs (Finset.mem_union_right _ (Finset.mem_insert_of_mem hi))

theorem feqPos (h : rRes (vQ L Q) (yOut P μ o L) = rRes (vQ L Q) (yOut P' μ' o L)) :
    FEq (fun t => vQ L Q t = true) (fun i : PosIdxY (yOut P μ o L) => posRT _ i.1)
      (fun i : PosIdxY (yOut P' μ' o L) => posRT _ i.1) :=
  ((feq_list (fun x => x) (fun x => x) (yOut P μ o L).diagonal (yOut P' μ' o L).diagonal
    (by have := congrArg RState.diagonal h; simpa [rRes] using this)).subtype (fun t => KeepZ t)).subtype (fun t => t.wt ≠ 0)

def ePos : {i : PosIdxY (yOut P μ o L) // aSupp Y (.inr i) ⊆ K} ≃
    {i : PosIdxY (yOut P' μ' o L) // aSupp Y' (.inr i) ⊆ K} :=
  transportP (feqPos hR) (fun _ h => phiA_v hK h) _ _ (fun i => ⟨fun h => ⟨i.1.2, h⟩, fun ⟨_, h⟩ => h⟩)
    (fun i => ⟨fun h => ⟨i.1.2, h⟩, fun ⟨_, h⟩ => h⟩)

theorem ePos_val (i : {i : PosIdxY (yOut P μ o L) // aSupp Y (.inr i) ⊆ K}) :
    posRT _ (ePos (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hR i).1.1 = posRT _ i.1.1 :=
  transportP_val (feqPos hR) (fun _ h => phiA_v hK h) _ _ _ _ i

def eAtom : ASub K Y ≃ ASub K Y' :=
  (sumSub (fun j => aSupp Y j ⊆ K)).trans ((Equiv.sumCongr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
    (ePos (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hR)).trans
      (sumSub (fun j => aSupp Y' j ⊆ K)).symm)

theorem posKind_congr {s s' : RState L} {i : PosIdxY s} {i' : PosIdxY s'}
    (e : posRT s' i'.1 = posRT s i.1) : kindY s' (.inr i') = kindY s (.inr i) := by
  show AtomKind.pos (posRT s' i'.1).deg (rlo _ i'.1.2) _ _ = AtomKind.pos (posRT s i.1).deg (rlo _ i.1.2) _ _
  have e' : s'.diagonal.get i'.1.1 = s.diagonal.get i.1.1 := e
  rw [rlo_congr e' i'.1.2 i.1.2, e]

theorem eAtom_kind (j : ASub K Y) :
    eraseρ ((Y').st.atom (eAtom (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hR j).1).kind =
      eraseρ ((Y).st.atom j.1).kind := by
  obtain ⟨a | i, h⟩ := j
  · rfl
  · exact congrArg eraseρ (posKind_congr (ePos_val (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus)
      hK hR ⟨i, h⟩))

theorem eAtom_book (j : ASub K Y) :
    (Y').st.part.phys ((Y').st.atom
        (eAtom (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hR j).1).book =
      (Y).st.part.phys ((Y).st.atom j.1).book := by
  obtain ⟨a | i, h⟩ := j
  · rfl
  · exact congrArg (fun t : RT L => (Partition.single L).phys (buf t.visit))
      (ePos_val (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hR ⟨i, h⟩)

/-! ### Ordinary records -/

def phiO (K : Finset (Fin L)) (t : RT L) : Prop :=
  ∃ h : KeepZ t, insert (rlo t h) ((Partition.single L).phys (buf t.visit)) ⊆ K

theorem phys_buf (t : RT L) :
    (Partition.single L).phys (buf t.visit) = (buf t.visit : Finset (Fin L)) := PX.phys_single _

include hK in
theorem phiO_v {t : RT L} (h : phiO K t) : vQ L Q t = true := by
  obtain ⟨hk, hs⟩ := h
  refine vQ_of_buf hK (buf_ne_of_keep hk) ?_
  intro i hi
  rw [phys_buf] at hs
  exact hs (Finset.mem_insert_of_mem hi)

theorem feqOrd (h : rRes (vQ L Q) (yOut P μ o L) = rRes (vQ L Q) (yOut P' μ' o L)) :
    FEq (fun t => vQ L Q t = true) (fun i : OrdIdxY (yOut P μ o L) => ordRT _ i.1)
      (fun i : OrdIdxY (yOut P' μ' o L) => ordRT _ i.1) :=
  ((feq_ordFamR (hullOK_vQ Q) h).subtype (fun t => KeepZ t)).subtype (fun t => t.wt ≠ 0)

def eOrd : OSub K Y ≃ OSub K Y' :=
  transportP (feqOrd hR) (fun _ h => phiO_v hK h) _ _ (fun i => ⟨fun h => ⟨i.1.2, h⟩, fun ⟨_, h⟩ => h⟩)
    (fun i => ⟨fun h => ⟨i.1.2, h⟩, fun ⟨_, h⟩ => h⟩)

theorem eOrd_val (i : OSub K Y) :
    ordRT _ (eOrd (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hR i).1.1 = ordRT _ i.1.1 :=
  transportP_val (feqOrd hR) (fun _ h => phiO_v hK h) _ _ _ _ i

/-! ### Origins -/

theorem feqOrig (h : ((yOrigs P μ o L).map okey).filter (fun q => vQ L Q q.2) =
    ((yOrigs P' μ' o L).map okey).filter (fun q => vQ L Q q.2)) :
    FEq (fun kk : ℕ × RT L => vQ L Q kk.2 = true)
      (fun r : OrigIdxY (yOrigs P μ o L) => okey ((yOrigs P μ o L).get r.1))
      (fun r : OrigIdxY (yOrigs P' μ' o L) => okey ((yOrigs P' μ' o L).get r.1)) :=
  by
    have h1 := (feq_list (v := fun q : ℕ × RT L => vQ L Q q.2) okey okey (yOrigs P μ o L)
      (yOrigs P' μ' o L) h).subtype (fun kk : ℕ × RT L => kk.2.wt ≠ 0)
    exact h1

def eOrig : GSub K Y ≃ GSub K Y' :=
  transportP (feqOrig hkey) (Φ := fun kk : ℕ × RT L =>
      (buf kk.2.visit : Finset (Fin L)) ⊆ K ∧ (buf kk.2.visit : Finset (Fin L)).Nonempty)
    (fun _ h => vQ_of_buf hK h.2 h.1) _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)

theorem eOrig_val (g : GSub K Y) :
    okey ((yOrigs P' μ' o L).get
      (eOrig (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hkey g).1.1) =
      okey ((yOrigs P μ o L).get g.1.1) :=
  transportP_val (feqOrig hkey) (Φ := fun kk : ℕ × RT L =>
      (buf kk.2.visit : Finset (Fin L)) ⊆ K ∧ (buf kk.2.visit : Finset (Fin L)).Nonempty)
    (fun _ h => vQ_of_buf hK h.2 h.1) _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl) g

theorem eOrig_seed (g : GSub K Y) :
    ((yOrigs P' μ' o L).get
      (eOrig (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hkey g).1.1).seed =
      ((yOrigs P μ o L).get g.1.1).seed :=
  congrArg Prod.snd (eOrig_val hK hkey g)

/-! ### Pending records -/

/-- The predicate on the terms of an origin with record `x`. -/
def phiP (K : Finset (Fin L)) (x t : RT L) : Prop :=
  KeepZ x ∧ Pt x.visit.lo t ∧ t.wt ≠ 0 ∧ (Partition.single L).phys (buf t.visit) ⊆ K

include hK in
theorem phiP_v {x t : RT L} (h : phiP K x t) : vQ L Q t = true := by
  obtain ⟨⟨y, hy⟩, ⟨h1, h2⟩, -, hs⟩ := h
  rw [phys_buf] at hs
  refine vQ_of_buf hK ⟨y, ?_⟩ hs
  rw [mem_buf]
  omega

/-- The pending names of an origin and of its image. -/
def fibE (g : GSub K Y) :
    FibT (yOrigs P μ o L) K g.1.1 ≃
      FibT (yOrigs P' μ' o L) K (eOrig (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hkey g).1.1 :=
  transportP (hfam _ _ (eOrig_val hK hkey g)) (Φ := phiP K ((yOrigs P μ o L).get g.1.1).seed)
    (fun _ h => phiP_v hK h) _ _
    (fun a => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, hpt _ a, h2, h3⟩, fun ⟨h1, _, h2, h3⟩ => ⟨h1, h2, h3⟩⟩)
    (fun a => by
      have h := hpt' (eOrig (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hkey g).1.1 a
      have hx := eOrig_seed (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hkey g
      unfold phiP
      rw [hx] at h ⊢
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h, h2, h3⟩, fun ⟨h1, _, h2, h3⟩ => ⟨h1, h2, h3⟩⟩)

theorem fibE_val (g : GSub K Y) (a : FibT (yOrigs P μ o L) K g.1.1) :
    ((yOrigs P' μ' o L).get
      (eOrig (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hkey g).1.1).fam.term
        (fibE (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hkey hfam hpt hpt' g a).1 = ((yOrigs P μ o L).get g.1.1).fam.term a.1 :=
  transportP_val (hfam _ _ (eOrig_val hK hkey g)) (Φ := phiP K ((yOrigs P μ o L).get g.1.1).seed)
    (fun _ h => phiP_v hK h) _ _ _ _ a

def ePend : PSub K Y ≃ PSub K Y' :=
  (dPend P n μ ω o plus K).trans ((Equiv.sigmaCongr
    (eOrig (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hkey)
    (fibE hK hkey hfam hpt hpt')).trans (dPend P' n' μ' ω' o plus K).symm)

theorem ePend_term (q : PSub K Y) :
    pendRT _ (ePend (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hkey hfam hpt hpt' q).1.1 = pendRT _ q.1.1 :=
  fibE_val hK hkey hfam hpt hpt' (PSub.orig q) ((dPend P n μ ω o plus K q).2)

theorem ePend_seed (q : PSub K Y) :
    ((yOrigs P' μ' o L).get (ePend (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hkey hfam hpt hpt' q).1.1.1).seed =
      ((yOrigs P μ o L).get q.1.1.1).seed :=
  eOrig_seed hK hkey (PSub.orig q)

/-! ### The local relation -/

/-- **The start's names inside `K ⊆ Q` correspond.** -/
def locIso : LocIso K Y Y' where
  k_eq := rfl
  cells := fun _ _ _ => Iff.rfl
  plus := fun _ _ => rfl
  ea := eAtom hK hR
  ea_kind := eAtom_kind hK hR
  ea_book := eAtom_book hK hR
  eo := eOrd hK hR
  eo_grade := fun i => congrArg RT.deg (eOrd_val hK hR i)
  eo_anchor := fun i => rlo_congr (eOrd_val hK hR i) (eOrd (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hR i).1.1.2 i.1.1.2
  eo_weight := fun i => congrArg (fun t : RT L => (t.wt : ℝ)) (eOrd_val hK hR i)
  eo_book := fun i => congrArg (fun t : RT L => (Partition.single L).phys (buf t.visit)) (eOrd_val hK hR i)
  ep := ePend hK hkey hfam hpt hpt'
  ep_grade := fun q => congrArg RT.deg (ePend_term hK hkey hfam hpt hpt' q)
  ep_anchor := fun q => rlo_congr (ePend_seed hK hkey hfam hpt hpt' q)
    (ePend (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hkey hfam hpt hpt' q).1.1.2.2 q.1.1.2.2
  ep_weight := fun q => congrArg (fun t : RT L => (t.wt : ℝ)) (ePend_term hK hkey hfam hpt hpt' q)
  ep_book := fun q =>
    congrArg (fun t : RT L => (Partition.single L).phys (buf t.visit)) (ePend_term hK hkey hfam hpt hpt' q)
  ep_base := fun q =>
    congrArg (fun t : RT L => (Partition.single L).phys (buf t.visit)) (ePend_term hK hkey hfam hpt hpt' q)
  eg := eOrig hK hkey
  eg_I := fun g => congrArg (fun t : RT L => (buf t.visit : Finset (Fin L))) (eOrig_seed hK hkey g)
  eg_n := fun g => congrArg RT.deg (eOrig_seed hK hkey g)
  eg_live := fun _ => rfl
  ep_orig := fun _ => rfl

end Iso

/-! ## The prefix rosters at two masks agreeing on `Q` -/

theorem pt_yPrun (N : ℕ) (μ : ℤ → Bool) (o : ℤ) (k : ℕ) :
    ∀ p ∈ yPrun N μ o L k, ∀ a, Pt p.seed.visit.lo (p.fam.term a) := by
  rintro ⟨b, x, F⟩ hp
  obtain ⟨-, hf⟩ := yPrun_fam N μ o k _ hp
  dsimp only at hf ⊢
  subst hf
  exact pt_famAt N μ o b x k

theorem feq_yPrun {v : RT L → Bool} (hv : HullOK v) (N : ℕ) {μ μ' : ℤ → Bool} {o : ℤ}
    (hm : ∀ x ∈ rLeaves L, v x = true → μ (o + x.visit.lo) = μ' (o + x.visit.lo)) (k : ℕ) :
    ∀ p ∈ yPrun N μ o L k, ∀ p' ∈ yPrun N μ' o L k, okey p' = okey p →
      FEq (fun t => v t = true) p.fam.term p'.fam.term := by
  rintro ⟨b, x, F⟩ hp ⟨b', x', F'⟩ hp' hk
  obtain ⟨-, hf⟩ := yPrun_fam N μ o k _ hp
  obtain ⟨-, hf'⟩ := yPrun_fam N μ' o k _ hp'
  simp only [okey, Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  dsimp only at hf hf' ⊢
  subst hf hf'
  exact feq_famAt hv N hm _ _ k

/-- **LR2, explicit margin: every margin `r` works, `r = 0` included.** Masks agreeing on `Q` give
`LocRel` on the sites of `Q` at distance `≥ r` from its ends, for every `r`, any numerics, samples, `o`,
`plus`, `L`. -/
theorem startReach_of (P P' : Params) (hKP : SB.K P = SB.K P') (r : ℕ) : StartReach P P' r := by
  intro L n n' μ μ' ω ω' o plus Q hμ
  have hK : ∀ i ∈ (Finset.univ.filter fun i : Fin L =>
      Q.lo + (r : ℤ) ≤ (i.val : ℤ) ∧ (i.val : ℤ) + (r : ℤ) ≤ Q.hi), Q.lo ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ Q.hi := by
    intro i hi
    rw [Finset.mem_filter] at hi
    omega
  have hv := hullOK_vQ (L := L) Q
  have hm := leaves_mask hμ
  have hR : rRes (vQ L Q) (yOut P μ o L) = rRes (vQ L Q) (yOut P' μ' o L) := by
    unfold yOut
    rw [← hKP]
    exact rRes_yRun hv _ hm _
  have hkey : ((yOrigs P μ o L).map okey).filter (fun q => vQ L Q q.2) =
      ((yOrigs P' μ' o L).map okey).filter (fun q => vQ L Q q.2) := by
    unfold yOrigs
    rw [← hKP]
    exact keys_yPrun hv _ hm _
  have mem' : ∀ r' : Fin (yOrigs P' μ' o L).length,
      (yOrigs P' μ' o L).get r' ∈ yPrun (SB.K P) μ' o L (SB.K P) := by
    intro r'
    have h := List.get_mem (yOrigs P' μ' o L) r'
    unfold yOrigs at h
    rw [hKP]
    exact h
  have hfam : ∀ r r', okey ((yOrigs P' μ' o L).get r') = okey ((yOrigs P μ o L).get r) →
      FEq (fun t => vQ L Q t = true) ((yOrigs P μ o L).get r).fam.term
        ((yOrigs P' μ' o L).get r').fam.term := fun r r' hk =>
    feq_yPrun hv _ hm _ _ (List.get_mem (yOrigs P μ o L) r) _ (mem' r') hk
  have hpt : ∀ r a, Pt ((yOrigs P μ o L).get r).seed.visit.lo (((yOrigs P μ o L).get r).fam.term a) :=
    fun r => pt_yPrun _ μ o _ _ (List.get_mem (yOrigs P μ o L) r)
  have hpt' : ∀ r a,
      Pt ((yOrigs P' μ' o L).get r).seed.visit.lo (((yOrigs P' μ' o L).get r).fam.term a) :=
    fun r => pt_yPrun _ μ' o _ _ (mem' r)
  exact ⟨locIso (n := n) (n' := n') (ω := ω) (ω' := ω') (plus := plus) hK hR hkey hfam hpt hpt'⟩

/-- **LR2** (`LRStart.startReach_exists`, statement copy). -/
theorem startReach_exists_aux (P P' : Params) (hK : SB.K P = SB.K P') (_hm : I1QNat.SameMeta P P') :
    ∃ r : ℕ, StartReach P P' r :=
  ⟨0, startReach_of P P' hK 0⟩

end PX.LR.LR2
