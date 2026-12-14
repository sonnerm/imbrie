import imbrie.I1RPShell
import imbrie.I1RLDefs
import imbrie.I1JPass
import imbrie.I1JRZ

/-! # I1RPAcc · selection, refusal, bases and accepted shells inside `K` (stage P-2)

Round `i1c`, worker Z6. Log `I1RP_log.md` §P-2.

For two states with the same names inside `K′` (`I1RLDefs.LocIso K′ Y Y′`), `K ⊆ K′`, `PosClos K K′` and `Book`
on both sides (`I1RPShell`), parameters with the same roster numbers (`I1QNat.SameMeta`) and refusal predicates
`lng`, `lng′` that agree on the selected principals inside `K` (`LocLng`; for (f3) this is `I1RPShell.isLongF_iff`):

* `sel_iff` (given that both selected sets are finite, `SelFin`), `short_iff`, `Rweight_eq`;
* `sLayer`, `phys_layer`, `sLayer_eq`, **`base_eq`**: the base `B_g` read as sites is local (two layers of positive
  atoms; one closure level suffices because every positive atom meeting the first layer lies inside `I(B_g)`);
* **`eAccK`**: the accepted shells `(g, t)` of the pass with `I(Σ_t) ⊆ K` correspond, with the same grade,
  weight and booking as sites (`eAccK_tg`, `eAccK_tw`, `eAccK_tb`) and the image of the principal (`eAccK_g`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1RPAcc

open PX PX.PW I1RLDefs I1RPShell I1JPass I1JRZ

variable {L : ℕ}

/-- The selected set is finite (it is on graded-finite states; otherwise `Weak.sel` selects nothing). -/
def SelFin (P : Params) (Y : GState L) : Prop := (Weak.selSet P Y.st).Finite

/-- **The refusal answers agree on the selected principals inside `K`.** -/
def LocLng {K' : Finset (Fin L)} {Y Y' : GState L} (e : LocIso K' Y Y') (P : Params) (K : Finset (Fin L))
    (lng : Y.st.ord.idx → Prop) (lng' : Y'.st.ord.idx → Prop) : Prop :=
  ∀ g : OSub K' Y, g.1 ∈ Weak.sel P Y.st → Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K →
    (lng' (e.eo g).1 ↔ lng g.1)

/-- **(f3): the answers agree with no hypothesis on values.** -/
theorem locLng_F {K K' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params} (e : LocIso K' Y Y')
    (hm : I1QNat.SameMeta P P') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y) (hcl' : PosClos K K' Y') :
    LocLng e P K (IsLongF P Y.st) (IsLongF P' Y'.st) :=
  fun g _ hg => isLongF_iff e hm hb hb' hcl hcl' g hg

section Sel
variable {K K' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}

theorem sel_iff (e : LocIso K' Y Y') (hm : I1QNat.SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    (g : OSub K' Y) : (e.eo g).1 ∈ Weak.sel P' Y'.st ↔ g.1 ∈ Weak.sel P Y.st := by
  rw [I1QNat.mem_sel_iff', I1QNat.mem_sel_iff']
  have h1 : (e.eo g).1 ∈ Weak.selSet P' Y'.st ↔ g.1 ∈ Weak.selSet P Y.st := by
    show P'.a Y'.st.k ≤ (Y'.st.ord.entry (e.eo g).1).grade ∧ (Y'.st.ord.entry (e.eo g).1).grade < P'.b Y'.st.k ↔
      P.a Y.st.k ≤ (Y.st.ord.entry g.1).grade ∧ (Y.st.ord.entry g.1).grade < P.b Y.st.k
    rw [e.eo_grade, e.k_eq, hm.a, hm.b]
  rw [h1]
  exact ⟨fun h => ⟨hf, h.2⟩, fun h => ⟨hf', h.2⟩⟩

theorem short_iff (e : LocIso K' Y Y') (hm : I1QNat.SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop} (hL : LocLng e P K lng lng')
    (g : OSub K' Y) (hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K) :
    (e.eo g).1 ∈ short P' Y'.st lng' ↔ g.1 ∈ short P Y.st lng := by
  unfold short
  rw [Finset.mem_filter, Finset.mem_filter, sel_iff e hm hf hf' g]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ((hL g h1 hg).2 h)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ((hL g h1 hg).1 h)⟩

theorem Rweight_eq (e : LocIso K' Y Y') (hm : I1QNat.SameMeta P P') {lng : Y.st.ord.idx → Prop}
    {lng' : Y'.st.ord.idx → Prop} (hL : LocLng e P K lng lng') (g : OSub K' Y) (hs : g.1 ∈ Weak.sel P Y.st)
    (hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K) :
    Rweight P' Y'.st lng' (e.eo g).1 = Rweight P Y.st lng g.1 := by
  unfold Rweight
  by_cases h : lng g.1
  · have h' := (hL g hs hg).2 h
    simp only [h, h', ↓reduceIte]
    exact e.eo_weight g
  · have h' : ¬ lng' (e.eo g).1 := fun h' => h ((hL g hs hg).1 h')
    simp only [h, h', ↓reduceIte]
    rw [hm.Cres, e.eo_grade, e.eo_weight]

end Sel

/-! ## Layers and bases, as sites -/

/-- One layer around a set of sites: the sites of the positive atoms meeting it. -/
def sLayer (Y : GState L) (S : Finset (Fin L)) : Finset (Fin L) :=
  S ∪ (Finset.univ.filter fun j => (Y.st.atom j).IsPos ∧
    (Y.st.part.phys (Y.st.atom j).book ∩ S).Nonempty).biUnion fun j => Y.st.part.phys (Y.st.atom j).book

theorem sub_sLayer (Y : GState L) (S : Finset (Fin L)) : S ⊆ sLayer Y S := Finset.subset_union_left

theorem phys_layer (Y : GState L) (B : Finset (Fin Y.st.part.n)) :
    Y.st.part.phys (Weak.layer Y.st B) = sLayer Y (Y.st.part.phys B) := by
  unfold Weak.layer sLayer
  rw [Partition.phys_union, I1RPCell.phys_biUnion]
  refine congrArg (Y.st.part.phys B ∪ ·) (congrArg (Finset.biUnion · _) (Finset.filter_congr fun j _ => ?_))
  rw [I1RPCell.inter_nonempty_iff]

theorem phys_base (Y : GState L) (g : Y.st.ord.idx) :
    Y.st.part.phys (Weak.base Y.st g) =
      sLayer Y (sLayer Y (Y.st.part.phys (Y.st.ord.entry g).book)) := by
  unfold Weak.base
  rw [phys_layer, phys_layer]

theorem book_sub_base (Y : GState L) (g : Y.st.ord.idx) :
    Y.st.part.phys (Y.st.ord.entry g).book ⊆ Y.st.part.phys (Weak.base Y.st g) := by
  rw [phys_base]
  exact (sub_sLayer _ _).trans (sub_sLayer _ _)

section Base
variable {K K' : Finset (Fin L)} {Y Y' : GState L}

/-- **One layer is local** for a set inside `K`. -/
theorem sLayer_eq (e : LocIso K' Y Y') (hcl : PosClos K K' Y) (hcl' : PosClos K K' Y')
    {S : Finset (Fin L)} (hS : S ⊆ K) : sLayer Y' S = sLayer Y S := by
  ext x
  simp only [sLayer, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨j', ⟨hp', hm'⟩, hx⟩)
    · exact Or.inl h
    · right
      obtain ⟨s, hs⟩ := hm'
      rw [Finset.mem_inter] at hs
      have hsupp : aSupp Y' j' ⊆ K' := hcl' j' hp' ⟨s, Finset.mem_inter.2 ⟨hs.1, hS hs.2⟩⟩
      have hj : (e.ea (e.ea.symm ⟨j', hsupp⟩)).1 = j' := by rw [Equiv.apply_symm_apply]
      have hk := e.ea_kind (e.ea.symm ⟨j', hsupp⟩)
      have hb := e.ea_book (e.ea.symm ⟨j', hsupp⟩)
      rw [hj] at hk hb
      refine ⟨(e.ea.symm ⟨j', hsupp⟩).1, ⟨(atom_meta' hk).1.1 hp', ?_⟩, ?_⟩
      · rw [← hb]; exact ⟨s, Finset.mem_inter.2 hs⟩
      · rw [← hb]; exact hx
  · rintro (h | ⟨j, ⟨hp, hm⟩, hx⟩)
    · exact Or.inl h
    · right
      obtain ⟨s, hs⟩ := hm
      rw [Finset.mem_inter] at hs
      have hsupp : aSupp Y j ⊆ K' := hcl j hp ⟨s, Finset.mem_inter.2 ⟨hs.1, hS hs.2⟩⟩
      refine ⟨(e.ea ⟨j, hsupp⟩).1, ⟨(atom_meta' (e.ea_kind ⟨j, hsupp⟩)).1.2 hp, ?_⟩, ?_⟩
      · rw [e.ea_book]; exact ⟨s, Finset.mem_inter.2 hs⟩
      · rw [e.ea_book]; exact hx

/-- **The base of a principal, as sites, is local** when it lies in `K`. -/
theorem base_eq (e : LocIso K' Y Y') (hcl : PosClos K K' Y) (hcl' : PosClos K K' Y') (g : OSub K' Y)
    (h : Y.st.part.phys (Weak.base Y.st g.1) ⊆ K) :
    Y'.st.part.phys (Weak.base Y'.st (e.eo g).1) = Y.st.part.phys (Weak.base Y.st g.1) := by
  rw [phys_base, phys_base, e.eo_book]
  rw [phys_base] at h
  rw [sLayer_eq e hcl hcl' ((sub_sLayer _ _).trans ((sub_sLayer _ _).trans h)),
    sLayer_eq e hcl hcl' ((sub_sLayer _ _).trans h)]

end Base

/-! ## The accepted shells inside `K` -/

section Acc
variable {K K' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}
  {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}

/-- Principals of the shells inside `K`. -/
abbrev GK (P : Params) (K K' : Finset (Fin L)) (Y : GState L) (lng : Y.st.ord.idx → Prop) : Type :=
  {g : OSub K' Y // g.1 ∈ short P Y.st lng ∧ Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K}

/-- Accepted shells of `g` inside `K`. -/
abbrev TK (P : Params) (K : Finset (Fin L)) (Y : GState L) (g : Y.st.ord.idx) : Type :=
  {t : {t // t ∈ Weak.shells Y.st g} //
    Weak.Accepted P Y.st g t.1 ∧ Y.st.part.phys (Weak.tBook Y.st g t.1) ⊆ K}

theorem book_sub_tBook (X : State L) (g : X.ord.idx) (t : ShellIx X.aIdx) :
    X.part.phys (X.ord.entry g).book ⊆ X.part.phys (Weak.tBook X g t) :=
  X.part.phys_mono Finset.subset_union_left

theorem oSupp_sub_of_book (hb : Book Y) {g : Y.st.ord.idx} {S : Finset (Fin L)}
    (h : Y.st.part.phys (Y.st.ord.entry g).book ⊆ S) : oSupp Y g ⊆ S :=
  Finset.insert_subset (h (hb.anchor g)) h

/-- Accepted shells inside `K`, by principal. -/
def accSig (P : Params) (lng : Y.st.ord.idx → Prop) (hKK : K ⊆ K') (hb : Book Y) :
    {x : AccIx P Y.st lng // Y.st.part.phys (tbX P Y.st lng x) ⊆ K} ≃
      Σ g : GK P K K' Y lng, TK P K Y g.1.1 where
  toFun x :=
    have hx := (I1JNat.mem_accSet P Y.st lng x.1.1).1 x.1.2
    have hg : Y.st.part.phys (Y.st.ord.entry x.1.1.1).book ⊆ K :=
      (book_sub_tBook Y.st x.1.1.1 x.1.1.2).trans x.2
    ⟨⟨⟨x.1.1.1, (oSupp_sub_of_book hb hg).trans hKK⟩, hx.1, hg⟩,
      ⟨⟨x.1.1.2, (Finset.mem_filter.1 hx.2).1⟩, (Finset.mem_filter.1 hx.2).2, x.2⟩⟩
  invFun y := ⟨⟨(y.1.1.1, y.2.1.1), (I1JNat.mem_accSet P Y.st lng _).2
      ⟨y.1.2.1, Finset.mem_filter.2 ⟨y.2.1.2, y.2.2.1⟩⟩⟩, y.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (e : LocIso K' Y Y') (hm : I1QNat.SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
  (hL : LocLng e P K lng lng') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
  (hcl' : PosClos K K' Y')

/-- The principals correspond. -/
def eGK : GK P K K' Y lng ≃ GK P' K K' Y' lng' :=
  Equiv.subtypeEquiv e.eo fun g => by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(short_iff e hm hf hf' hL g h2).2 h1, by rw [e.eo_book]; exact h2⟩
    · rintro ⟨h1, h2⟩
      have h2' : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K := by rw [← e.eo_book]; exact h2
      exact ⟨(short_iff e hm hf hf' hL g h2').1 h1, h2'⟩

/-- The accepted shells inside `K` of a principal and of its image correspond. -/
def eTK (g : GK P K K' Y lng) : TK P K Y g.1.1 ≃ TK P' K Y' (eGK e hm hf hf' hL g).1.1 :=
  Equiv.subtypeEquiv (shellE e hb hb' hcl hcl' g.1 g.2.2) fun t => by
    obtain ⟨_, _, h3, h4⟩ := shellE_data (P := P) (P' := P') e hm hb hb' hcl hcl' g.1 g.2.2 t
    show _ ↔ Weak.Accepted P' Y'.st (e.eo g.1).1 (shellE e hb hb' hcl hcl' g.1 g.2.2 t).1 ∧
      Y'.st.part.phys (Weak.tBook Y'.st (e.eo g.1).1 (shellE e hb hb' hcl hcl' g.1 g.2.2 t).1) ⊆ K
    rw [h3, h4]

/-- **The accepted shells inside `K` correspond.** -/
def eAccK (hKK : K ⊆ K') :
    {x : AccIx P Y.st lng // Y.st.part.phys (tbX P Y.st lng x) ⊆ K} ≃
      {x' : AccIx P' Y'.st lng' // Y'.st.part.phys (tbX P' Y'.st lng' x') ⊆ K} :=
  (accSig P lng hKK hb).trans ((Equiv.sigmaCongr (eGK e hm hf hf' hL)
    (eTK e hm hf hf' hL hb hb' hcl hcl')).trans (accSig P' lng' hKK hb').symm)

theorem eAccK_val (hKK : K ⊆ K')
    (x : {x : AccIx P Y.st lng // Y.st.part.phys (tbX P Y.st lng x) ⊆ K}) :
    ∃ (g : OSub K' Y) (hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K)
      (t : {t // t ∈ Weak.shells Y.st g.1}),
      x.1.1.1 = g.1 ∧ x.1.1.2 = t.1 ∧
      (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1.1.1 = (e.eo g).1 ∧
      (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1.1.2 = (shellE e hb hb' hcl hcl' g hg t).1 :=
  ⟨((accSig P lng hKK hb) x).1.1, ((accSig P lng hKK hb) x).1.2.2, ((accSig P lng hKK hb) x).2.1,
    rfl, rfl, rfl, rfl⟩

theorem eAccK_data (hKK : K ⊆ K')
    (x : {x : AccIx P Y.st lng // Y.st.part.phys (tbX P Y.st lng x) ⊆ K}) :
    tgX P' Y'.st lng' (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1 = tgX P Y.st lng x.1 ∧
      twX P' Y'.st lng' (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1 = twX P Y.st lng x.1 ∧
      Y'.st.part.phys (tbX P' Y'.st lng' (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1) =
        Y.st.part.phys (tbX P Y.st lng x.1) := by
  obtain ⟨g, hg, t, h1, h2, h3, h4⟩ := eAccK_val e hm hf hf' hL hb hb' hcl hcl' hKK x
  obtain ⟨d1, d2, d3, -⟩ := shellE_data (P := P) (P' := P') e hm hb hb' hcl hcl' g hg t
  show Weak.tGrade P' Y'.st (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1.1.1
      (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1.1.2 = Weak.tGrade P Y.st x.1.1.1 x.1.1.2 ∧
    Weak.tWeight P' Y'.st (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1.1.1
      (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1.1.2 = Weak.tWeight P Y.st x.1.1.1 x.1.1.2 ∧
    Y'.st.part.phys (Weak.tBook Y'.st (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1.1.1
      (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1.1.2) = Y.st.part.phys (Weak.tBook Y.st x.1.1.1 x.1.1.2)
  rw [h1, h2, h3, h4]
  exact ⟨d1, d2, d3⟩

end Acc

end I1RPAcc
