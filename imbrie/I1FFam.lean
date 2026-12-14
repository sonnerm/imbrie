import imbrie.I1FRun
import imbrie.I1FTens
import imbrie.I1FCalc
import imbrie.I1FEmb
import imbrie.I1FEmbZ

/-!
# I1FFam: the invariant of Lemma C, the local algebras of the units, and Lemma Dec

Part of the proof of W11 (`i1_structure.md` 4.3–4.4) for every model of the interface `I1FRun`
(log `imbrie/I1F_log.md`).

* `Gen s n`: the generators of the units of a set of sites `n` (IS 4.3, the set `𝒰`): `Z_i` for the
  free sites `i ∈ n`, the table `K_P` of every non-collapsed current core `P ⊆ n`, and `Z_j`,
  `j ∈ P`, for every collapsed current core `P ⊆ n`. `Comm s n X`: `X` commutes with all of them;
  `Bicomm s n E`: `E` commutes with every such `X` ("a function of the units of `n`").
  (On a collapsed core IS asks `X = τ_P(X)`; commuting with its `Z_j` is weaker, so `𝔅 ⊆ Comm`, and
  the families below use the `Z` basis on collapsed cores, one choice of "any orthonormal basis on
  the collapsed controls", IS 4.4 l.545.)
* `Inv par s`: the invariant `𝔍` = (I0)–(I3) of IS 4.4, with (I3) in the form "a block form whose
  contexts are functions of the controls, with gaps `> g_B` if `χ_B ≠ 0`", plus the geometry
  (G1)–(G3) of IS 4.1 that the births carry (`geo`).
* `cond_commute` (step (D3) of Lemma Dec): an operator commuting with the contexts and with `K_P`
  commutes with every conditional eigenprojector `F_{y,a} E_y` of a non-collapsed core.
* `fam_exists` (**Lemma Dec**, the family): for a set `n` closed under controls there is a complete
  family of rank-one projectors on `ℋ_n`, each a function of the units of `n`, with `2^{|n|}` members.
-/

set_option autoImplicit false

noncomputable section

namespace I1FFam

open MBL I1FTens I1FCalc I1FEmb I1FEmbZ I1FRun

variable {L : ℕ}

/-- The generators of the units of `n`. -/
inductive Gen (s : St L) (n : Finset (Fin L)) : Op L → Prop
  | z {i : Fin L} (hi : i ∈ free s) (hn : i ∈ n) : Gen s n (Zs i)
  | k {P : Core L} (hP : P ∈ cores s) (hn : P.B ⊆ n) (hχ : P.χ ≠ 0) : Gen s n P.K
  | c {P : Core L} (hP : P ∈ cores s) (hn : P.B ⊆ n) (hχ : P.χ = 0) {j : Fin L} (hj : j ∈ P.B) :
      Gen s n (Zs j)

/-- `X` commutes with the generators of `n`. -/
def Comm (s : St L) (n : Finset (Fin L)) (X : Op L) : Prop := ∀ G, Gen s n G → Commute X G

/-- `E` commutes with everything that commutes with the generators of `n`. -/
def Bicomm (s : St L) (n : Finset (Fin L)) (E : Op L) : Prop := ∀ X, Comm s n X → Commute X E

/-- **The invariant `𝔍` of `i1_structure.md` 4.4** ((I0)–(I3)), with the geometry of 4.1. -/
structure Inv (par : Params) (s : St L) : Prop where
  /-- (G1), (G3) (i): an older guard misses a younger one or lies in it outside its core -/
  geo : (cores s).Pairwise (fun P P' => Disjoint P.S P'.S ∨ P.S ⊆ P'.S \ P'.B)
  sub : ∀ P ∈ cores s, P.B ⊆ P.S
  ne : ∀ P ∈ cores s, P.B.Nonempty
  g_pos : ∀ P ∈ cores s, 0 < P.g
  gate : ∀ P ∈ cores s, GateOK par P
  /-- (I0) -/
  K_herm : ∀ P ∈ cores s, star P.K = P.K
  K_loc : ∀ P ∈ cores s, Loc P.S P.K
  a_herm : ∀ a ∈ atoms s, star a.val = a.val
  a_loc : ∀ a ∈ atoms s, Loc a.supp a.val
  a_bare : ∀ a ∈ atoms s, a.bare = true → (∃ c : ℝ, a.val = bareVal c a.supp) ∧ a.supp ⊆ free s
  /-- (I1) -/
  KK : ∀ P ∈ cores s, ∀ P' ∈ cores s, Commute P.K P'.K
  Ktriv : ∀ P ∈ cores s, ∀ P' ∈ cores s, P ≠ P' → (P.χ = 0 ∨ Disjoint P'.S P.B) → Loc P.Bᶜ P'.K
  KZ : ∀ P ∈ cores s, ∀ i ∈ free s, Commute P.K (Zs i)
  /-- (I2) -/
  aZ : ∀ a ∈ atoms s, ∀ i ∈ free s, Commute a.val (Zs i)
  aK : ∀ a ∈ atoms s, ∀ P ∈ cores s, Commute a.val P.K
  acol : ∀ a ∈ atoms s, ∀ P ∈ cores s, P.χ = 0 → Loc P.Bᶜ a.val
  aold : s.ref.Pairwise (fun x y => ∀ a P, x = Item.atom a → y = Item.core P → Loc P.Bᶜ a.val)
  /-- (I3) -/
  blk : ∀ P ∈ cores s, ∃ bf : BlockForm P.B (P.S \ P.B) P.K,
    (∀ y, Bicomm s (P.S \ P.B) (bf.E y)) ∧
    (P.χ ≠ 0 → ∀ y a a', a ≠ a' → P.g < |bf.lam y a - bf.lam y a'|)

section Basic
variable {par : Params} {s : St L}

theorem geo_sym (hI : Inv par s) {P P' : Core L} (hP : P ∈ cores s) (hP' : P' ∈ cores s)
    (hne : P ≠ P') : Disjoint P.S P'.S ∨ P.S ⊆ P'.S \ P'.B ∨ P'.S ⊆ P.S \ P.B := by
  let R : Core L → Core L → Prop := fun P P' => Disjoint P.S P'.S ∨ P.S ⊆ P'.S \ P'.B
  let R' : Core L → Core L → Prop := fun P P' => R P P' ∨ R P' P
  have : Std.Symm R' := ⟨fun _ _ h => h.symm⟩
  have h := (hI.geo.imp (R := R) (S := R') Or.inl).forall hP hP' hne
  rcases h with (h | h) | (h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)

/-- The generators commute pairwise. -/
theorem gen_comm (hI : Inv par s) {n n' : Finset (Fin L)} {G G' : Op L} (hG : Gen s n G)
    (hG' : Gen s n' G') : Commute G G' := by
  have hZK : ∀ {P : Core L} {j : Fin L}, P ∈ cores s → ∀ P' ∈ cores s, P.χ = 0 → P'.χ ≠ 0 →
      j ∈ P.B → Commute P'.K (Zs j) := by
    intro P j hP P' hP' hχ hχ' hj
    have hne : P ≠ P' := fun h => hχ' (h ▸ hχ)
    exact (hI.Ktriv P hP P' hP' hne (Or.inl hχ)).commute (loc_Zs j)
      (Finset.disjoint_singleton_right.mpr fun h => (Finset.mem_compl.mp h) hj)
  cases hG with
  | z hi hn =>
    cases hG' with
    | z => exact Zs_commute _ _
    | k hP hn hχ => exact (hI.KZ _ hP _ hi).symm
    | c => exact Zs_commute _ _
  | k hP hn hχ =>
    cases hG' with
    | z hi hn' => exact hI.KZ _ hP _ hi
    | k hP' hn' hχ' => exact hI.KK _ hP _ hP'
    | c hP' hn' hχ' hj => exact hZK hP' _ hP hχ' hχ hj
  | c hP hn hχ hj =>
    cases hG' with
    | z => exact Zs_commute _ _
    | k hP' hn' hχ' => exact (hZK hP _ hP' hχ hχ' hj).symm
    | c => exact Zs_commute _ _

theorem comm_of_gen (hI : Inv par s) {n n' : Finset (Fin L)} {G : Op L} (hG : Gen s n G) :
    Comm s n' G := fun _ hG' => gen_comm hI hG hG'

theorem Bicomm.comm (hI : Inv par s) {n : Finset (Fin L)} {E : Op L} (hE : Bicomm s n E) :
    Comm s n E := fun G hG => (hE G (comm_of_gen hI hG)).symm

theorem Gen.mono {n n' : Finset (Fin L)} (h : n ⊆ n') {G : Op L} (hG : Gen s n G) : Gen s n' G := by
  cases hG with
  | z hi hn => exact Gen.z hi (h hn)
  | k hP hn hχ => exact Gen.k hP (hn.trans h) hχ
  | c hP hn hχ hj => exact Gen.c hP (hn.trans h) hχ hj

theorem Comm.mono {n n' : Finset (Fin L)} (h : n ⊆ n') {X : Op L} (hX : Comm s n' X) :
    Comm s n X := fun G hG => hX G (hG.mono h)

/-- `Gen` depends only on the free sites and the cores inside `n`. -/
theorem gen_congr {s s' : St L} {n : Finset (Fin L)} (hf : ∀ i ∈ n, i ∈ free s ↔ i ∈ free s')
    (hc : ∀ P : Core L, P.B ⊆ n → (P ∈ cores s ↔ P ∈ cores s')) (G : Op L) :
    Gen s n G ↔ Gen s' n G := by
  constructor
  · intro hG
    cases hG with
    | z hi hn => exact Gen.z ((hf _ hn).mp hi) hn
    | k hP hn hχ => exact Gen.k ((hc _ hn).mp hP) hn hχ
    | c hP hn hχ hj => exact Gen.c ((hc _ hn).mp hP) hn hχ hj
  · intro hG
    cases hG with
    | z hi hn => exact Gen.z ((hf _ hn).mpr hi) hn
    | k hP hn hχ => exact Gen.k ((hc _ hn).mpr hP) hn hχ
    | c hP hn hχ hj => exact Gen.c ((hc _ hn).mpr hP) hn hχ hj

theorem bicomm_congr {s s' : St L} {n : Finset (Fin L)} (hf : ∀ i ∈ n, i ∈ free s ↔ i ∈ free s')
    (hc : ∀ P : Core L, P.B ⊆ n → (P ∈ cores s ↔ P ∈ cores s')) {E : Op L}
    (hE : Bicomm s n E) : Bicomm s' n E :=
  fun X hX => hE X fun G hG => hX G ((gen_congr hf hc G).mp hG)

end Basic

/-! ## Resolutions: products, refinement -/

theorem res_prod {ι κ : Type*} [Fintype ι] [Fintype κ] {E : ι → Op L} {F : κ → Op L}
    (hE : IsRes E) (hF : IsRes F) (hc : ∀ i k, Commute (E i) (F k)) :
    IsRes (fun p : ι × κ => E p.1 * F p.2) where
  idem p := by
    show E p.1 * F p.2 * (E p.1 * F p.2) = E p.1 * F p.2
    rw [mul_assoc, ← mul_assoc (F p.2), ← (hc p.1 p.2).eq, mul_assoc, hF.idem, ← mul_assoc, hE.idem]
  orth p q h := by
    show E p.1 * F p.2 * (E q.1 * F q.2) = 0
    rw [mul_assoc, ← mul_assoc (F p.2), ← (hc q.1 p.2).eq, mul_assoc, ← mul_assoc]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
      rw [hF.orth _ _ h2, mul_zero]
    · rw [hE.orth _ _ h1, zero_mul]
  sum := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hF.sum, mul_one, hE.sum]

/-- A rank-one projector on `n` lies under exactly one member of a complete family of projectors
supported in `n` that it commutes with. -/
theorem refine_atomic {n m : Finset (Fin L)} (hm : m ⊆ n) {E : Op L} (hE : Atomic n E)
    {ι : Type*} [Fintype ι] {G : ι → Op L} (hG : IsRes G) (hGloc : ∀ y, Loc m (G y))
    (hc : ∀ y, Commute E (G y)) : ∃ y, E * G y = E ∧ ∀ y', y' ≠ y → E * G y' = 0 := by
  classical
  choose c hcE using fun y => hE.min (G y) ((hGloc y).mono hm)
  have hEG : ∀ y, E * G y = c y • E := fun y => by
    rw [← hcE y, mul_assoc, (hc y).symm.eq, ← mul_assoc, hE.idem]
  have hsq : ∀ y, c y * c y = c y := fun y => by
    have h1 : E * G y * G y = E * G y := by rw [mul_assoc, hG.idem]
    rw [hEG, smul_mul_assoc, hEG, smul_smul] at h1
    have h2 : (c y * c y - c y) • E = 0 := by rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hE.ne)
  have hsum : ∑ y, c y = 1 := by
    have h1 : E * ∑ y, G y = E := by rw [hG.sum, mul_one]
    rw [Finset.mul_sum] at h1
    simp only [hEG] at h1
    rw [← Finset.sum_smul] at h1
    have h2 : (∑ y, c y - 1) • E = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hE.ne)
  obtain ⟨y, hy⟩ : ∃ y, c y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero fun y _ => hcon y] at hsum
    exact zero_ne_one hsum
  have hc1 : c y = 1 := by
    have := hsq y
    have h2 : c y * (c y - 1) = 0 := by rw [mul_sub, this, mul_one, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hy)
  have hEy : E * G y = E := by rw [hEG, hc1, one_smul]
  refine ⟨y, hEy, fun y' hy' => ?_⟩
  rw [← hEy, mul_assoc, hG.orth _ _ (Ne.symm hy'), mul_zero]

/-! ## Step (D3) of Lemma Dec: the conditional eigenprojectors -/

/-- An operator that commutes with the contexts `E_y` and with `K = Σ λ_{y,a} F_{y,a} E_y` commutes
with every `F_{y,a} E_y`, if the spectrum of every block is simple. -/
theorem cond_commute {B c : Finset (Fin L)} {K : Op L} (bf : BlockForm B c K) (hd : Disjoint B c)
    (hsimple : ∀ y a a', a ≠ a' → bf.lam y a ≠ bf.lam y a') {X : Op L}
    (hXE : ∀ y, Commute X (bf.E y)) (hXK : Commute X K) (y : Cfg c) (a : Cfg B) :
    Commute X (bf.F y a * bf.E y) := by
  classical
  have hFE : ∀ y y' b, Commute (bf.F y b) (bf.E y') := fun y y' b =>
    (bf.F_atomic y b).loc.commute (bf.E_atomic y').loc hd
  -- the partial resolution at `y`, completed by `1 − E_y`
  let R : Option (Cfg B) → Op L := fun o => match o with
    | none => 1 - bf.E y
    | some b => bf.F y b * bf.E y
  let lam' : Option (Cfg B) → ℝ := fun o => match o with
    | none => 0
    | some b => bf.lam y b
  have hEi := (bf.E_res).idem y
  have hFi := (bf.F_res y).idem
  have hRE : ∀ b, bf.F y b * bf.E y * bf.E y = bf.F y b * bf.E y := fun b => by
    rw [mul_assoc, hEi]
  have hR : IsRes R := by
    refine ⟨fun o => ?_, fun o o' h => ?_, ?_⟩
    · cases o with
      | none => show (1 - bf.E y) * (1 - bf.E y) = 1 - bf.E y
                rw [sub_mul, one_mul, mul_sub, mul_one, hEi, sub_self, sub_zero]
      | some b => show bf.F y b * bf.E y * (bf.F y b * bf.E y) = bf.F y b * bf.E y
                  rw [mul_assoc, ← mul_assoc (bf.E y), ← (hFE y y b).eq, mul_assoc, hEi,
                    ← mul_assoc, hFi]
    · cases o with
      | none =>
        cases o' with
        | none => exact absurd rfl h
        | some b => show (1 - bf.E y) * (bf.F y b * bf.E y) = 0
                    rw [sub_mul, one_mul, ← mul_assoc, ← (hFE y y b).eq, mul_assoc, hEi, sub_self]
      | some b =>
        cases o' with
        | none => show bf.F y b * bf.E y * (1 - bf.E y) = 0
                  rw [mul_sub, mul_one, hRE, sub_self]
        | some b' =>
          have hb : b ≠ b' := fun hb => h (by rw [hb])
          show bf.F y b * bf.E y * (bf.F y b' * bf.E y) = 0
          rw [mul_assoc, ← mul_assoc (bf.E y), ← (hFE y y b').eq, mul_assoc, hEi, ← mul_assoc,
            (bf.F_res y).orth _ _ hb, zero_mul]
    · rw [Fintype.sum_option]
      show (1 - bf.E y) + ∑ b, bf.F y b * bf.E y = 1
      rw [← Finset.sum_mul, (bf.F_res y).sum, one_mul, sub_add_cancel]
  have hKE : K * bf.E y = resOp R lam' := by
    rw [resOp, Fintype.sum_option]
    show K * bf.E y = ((0 : ℝ) : ℂ) • (1 - bf.E y) + ∑ b, (bf.lam y b : ℂ) • (bf.F y b * bf.E y)
    rw [Complex.ofReal_zero, zero_smul, zero_add, congrArg (· * bf.E y) bf.eq, Finset.sum_mul]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_mul_assoc, hRE]
    · intro y' _ hy'
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [smul_mul_assoc, mul_assoc, (bf.E_res).orth _ _ hy', mul_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ y) h
  have hXKE : Commute X (resOp R lam') := by
    rw [← hKE]
    exact hXK.mul_right (hXE y)
  have hsp : sproj R lam' (bf.lam y a) * bf.E y = bf.F y a * bf.E y := by
    rw [sproj_eq_diag, Fintype.sum_option, add_mul, Finset.sum_mul]
    have h0 : (if lam' none = bf.lam y a then (1 : ℂ) else 0) • R none * bf.E y = 0 := by
      show (if lam' none = bf.lam y a then (1 : ℂ) else 0) • (1 - bf.E y) * bf.E y = 0
      rw [smul_mul_assoc, sub_mul, one_mul, hEi, sub_self, smul_zero]
    rw [h0, zero_add, Finset.sum_eq_single a]
    · show (if bf.lam y a = bf.lam y a then (1 : ℂ) else 0) • (bf.F y a * bf.E y) * bf.E y = _
      simp only [↓reduceIte, one_smul, hRE]
    · intro b _ hb
      show (if bf.lam y b = bf.lam y a then (1 : ℂ) else 0) • (bf.F y b * bf.E y) * bf.E y = 0
      simp only [hsimple y b a hb, ↓reduceIte, zero_smul, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ a) h
  rw [← hsp]
  exact (hR.commute_sproj lam' hXKE _).mul_right (hXE y)

/-- The gaps of a non-collapsed core give a simple spectrum in every block. -/
theorem simple_of_gap {B c : Finset (Fin L)} {K : Op L} (bf : BlockForm B c K) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ y a a', a ≠ a' → g < |bf.lam y a - bf.lam y a'|) :
    ∀ y a a', a ≠ a' → bf.lam y a ≠ bf.lam y a' := fun y a a' h he => by
  have := hgap y a a' h
  rw [he, sub_self, abs_zero] at this
  exact hg.asymm this

/-- **(N4)** For a non-collapsed core, the conditional eigenprojectors are functions of the units
of its guard. -/
theorem cond_bicomm {par : Params} {s : St L} (hI : Inv par s) {P : Core L} (hP : P ∈ cores s)
    (hχ : P.χ ≠ 0) {bf : BlockForm P.B (P.S \ P.B) P.K}
    (hbic : ∀ y, Bicomm s (P.S \ P.B) (bf.E y))
    (hgap : ∀ y a a', a ≠ a' → P.g < |bf.lam y a - bf.lam y a'|) (y : Cfg (P.S \ P.B))
    (a : Cfg P.B) : Bicomm s P.S (bf.F y a * bf.E y) := by
  intro X hX
  exact cond_commute bf Finset.disjoint_sdiff (simple_of_gap bf (hI.g_pos P hP) hgap)
    (fun y' => hbic y' X (hX.mono Finset.sdiff_subset))
    (hX _ (Gen.k hP (hI.sub P hP) hχ)) y a

/-! ## Lemma Dec: a family of rank-one projectors for a set closed under controls -/

/-- `n` is closed under controls: a current core that meets `n` has its guard in `n`. -/
def Closed (s : St L) (n : Finset (Fin L)) : Prop := ∀ P ∈ cores s, ¬ Disjoint P.B n → P.S ⊆ n

theorem card_cfg (n : Finset (Fin L)) : Fintype.card (Cfg n) = 2 ^ n.card := by
  simp [Cfg]

/-- **Lemma Dec, the family** (IS 4.3 l.371–383): for `n` closed under controls, a complete family
of `2^{|n|}` rank-one projectors on `ℋ_n`, each a function of the units of `n`: on the free sites
the `Z` basis, on a non-collapsed core its conditional eigenprojectors, on a collapsed core the `Z`
basis. -/
theorem fam_exists {par : Params} {s : St L} (hI : Inv par s) :
    ∀ (N : ℕ) (n : Finset (Fin L)), n.card ≤ N → Closed s n →
      ∃ (ι : Type) (_ : Fintype ι) (E : ι → Op L), Fintype.card ι = 2 ^ n.card ∧ IsRes E ∧
        (∀ z, Atomic n (E z)) ∧ (∀ z, Bicomm s n (E z)) := by
  classical
  intro N
  induction N with
  | zero =>
    intro n hn _
    have hn0 : n = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hn)
    subst hn0
    refine ⟨Cfg (∅ : Finset (Fin L)), inferInstance, zproj ∅, card_cfg _, zproj_isRes _,
      atomic_zproj _, fun z X _ => ?_⟩
    exact commute_zproj (fun i hi => absurd hi (Finset.notMem_empty i)) z
  | succ N ih =>
    intro n hn hcl
    by_cases hcore : ∃ P ∈ cores s, P.B ⊆ n
    · -- the core inside `n` with the largest guard is no other core's control
      let T : Finset (Core L) := ((cores s).filter fun P => decide (P.B ⊆ n)).toFinset
      have hT : T.Nonempty := by
        obtain ⟨P, hP, hPn⟩ := hcore
        exact ⟨P, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hP, decide_eq_true hPn⟩)⟩
      obtain ⟨P, hPT, hPmax⟩ := Finset.exists_max_image T (fun P => P.S.card) hT
      have hP : P ∈ cores s := (List.mem_filter.mp (List.mem_toFinset.mp hPT)).1
      have hPn : P.B ⊆ n := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hPT)).2
      have hPne := hI.ne P hP
      have hPS : P.S ⊆ n := hcl P hP (Finset.not_disjoint_iff_nonempty_inter.mpr
        (by rw [Finset.inter_eq_left.mpr hPn]; exact hPne))
      set n' := n \ P.B with hn'
      have hdisj : Disjoint n' P.B := Finset.sdiff_disjoint
      have hunion : n' ∪ P.B = n := Finset.sdiff_union_of_subset hPn
      have hcard : n'.card ≤ N := by
        have : n'.card < n.card := Finset.card_lt_card (Finset.sdiff_ssubset hPn hPne)
        omega
      have hcl' : Closed s n' := by
        intro P0 hP0 hmeet
        have hmeet' : ¬ Disjoint P0.B n := fun h => hmeet (h.mono_right Finset.sdiff_subset)
        have hS0 := hcl P0 hP0 hmeet'
        have hne0 : P0 ≠ P := by
          rintro rfl
          exact hmeet Finset.disjoint_sdiff
        refine Finset.subset_sdiff.mpr ⟨hS0, ?_⟩
        by_contra hc
        rcases geo_sym hI hP0 hP hne0 with h | h | h
        · exact hc (h.mono_right (hI.sub P hP))
        · exact hc (Finset.disjoint_of_subset_left h Finset.sdiff_disjoint)
        · -- `P` is a control of `P0`: `|S_P| < |S_{P0}|`, against maximality
          have hlt : P.S.card < P0.S.card := by
            obtain ⟨x, hx⟩ := hI.ne P0 hP0
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset (h.trans Finset.sdiff_subset)]
            exact ⟨x, hI.sub P0 hP0 hx, fun hxP => (Finset.mem_sdiff.mp (h hxP)).2 hx⟩
          have hP0T : P0 ∈ T := List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨hP0, decide_eq_true ((hI.sub P0 hP0).trans hS0)⟩)
          exact absurd (hPmax P0 hP0T) (not_le.mpr hlt)
      obtain ⟨ι', hι', E', hcard', hres', hat', hbic'⟩ := ih n' hcard hcl'
      have hEx : ∀ z, ∀ X, Comm s n X → Commute X (E' z) := fun z X hX =>
        hbic' z X (hX.mono Finset.sdiff_subset)
      by_cases hχ : P.χ = 0
      · -- a collapsed core: the `Z` basis on it
        refine ⟨ι' × Cfg P.B, inferInstance, fun p => E' p.1 * zproj P.B p.2, ?_,
          res_prod hres' (zproj_isRes P.B) (fun z σ => (hat' z).loc.commute (atomic_zproj P.B σ).loc
            hdisj), fun p => ?_, fun p X hX => ?_⟩
        · rw [Fintype.card_prod, hcard', card_cfg, ← pow_add, ← hunion,
            Finset.card_union_of_disjoint hdisj]
        · rw [← hunion]
          exact (hat' p.1).mul (atomic_zproj P.B p.2) hdisj
        · exact (hEx p.1 X hX).mul_right (commute_zproj (fun j hj => hX _ (Gen.c hP hPn hχ hj)) _)
      · -- a non-collapsed core: its conditional eigenprojectors, at the context of each `z`
        obtain ⟨bf, hbic, hgap⟩ := hI.blk P hP
        have hgap' := hgap hχ
        have hsub : P.S \ P.B ⊆ n' := Finset.sdiff_subset_sdiff hPS (le_refl _)
        have href : ∀ z, ∃ y, E' z * bf.E y = E' z ∧ ∀ y', y' ≠ y → E' z * bf.E y' = 0 :=
          fun z => refine_atomic hsub (hat' z) bf.E_res (fun y => (bf.E_atomic y).loc)
            fun y => hbic y (E' z) (((hbic' z).comm hI).mono hsub)
        choose η hη using href
        have hFE : ∀ (y : Cfg (P.S \ P.B)) (a : Cfg P.B) z, Commute (bf.F y a) (E' z) :=
          fun y a z => (bf.F_atomic y a).loc.commute (hat' z).loc hdisj.symm
        refine ⟨ι' × Cfg P.B, inferInstance, fun p => E' p.1 * bf.F (η p.1) p.2, ?_, ?_,
          fun p => ?_, fun p X hX => ?_⟩
        · rw [Fintype.card_prod, hcard', card_cfg, ← pow_add, ← hunion,
            Finset.card_union_of_disjoint hdisj]
        · refine ⟨fun p => ?_, fun p q h => ?_, ?_⟩
          · show E' p.1 * bf.F (η p.1) p.2 * (E' p.1 * bf.F (η p.1) p.2) = _
            rw [(hFE _ _ _).mul_mul_mul_comm, hres'.idem, (bf.F_res _).idem]
          · show E' p.1 * bf.F (η p.1) p.2 * (E' q.1 * bf.F (η q.1) q.2) = 0
            rw [(hFE _ _ _).mul_mul_mul_comm]
            by_cases h1 : p.1 = q.1
            · have h2 : p.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
              rw [← h1, (bf.F_res _).orth _ _ h2, mul_zero]
            · rw [hres'.orth _ _ h1, zero_mul]
          · rw [Fintype.sum_prod_type]
            simp only [← Finset.mul_sum, (bf.F_res _).sum, mul_one, hres'.sum]
        · rw [← hunion]
          exact (hat' p.1).mul (bf.F_atomic _ p.2) hdisj
        · have hXS : Comm s P.S X := hX.mono hPS
          have hQ := cond_bicomm hI hP hχ hbic hgap' (η p.1) p.2 X hXS
          have he : E' p.1 * bf.F (η p.1) p.2 =
              E' p.1 * (bf.F (η p.1) p.2 * bf.E (η p.1)) := by
            rw [((bf.F_atomic _ _).loc.commute (bf.E_atomic _).loc Finset.disjoint_sdiff).eq,
              ← mul_assoc, (hη p.1).1]
          show Commute X (E' p.1 * bf.F (η p.1) p.2)
          rw [he]
          exact (hEx p.1 X hX).mul_right hQ
    · -- no core inside `n`: every site of `n` is free
      push Not at hcore
      have hfree : ∀ i ∈ n, i ∈ free s := by
        intro i hi
        simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
        intro P hP hiP
        have hmeet : ¬ Disjoint P.B n :=
          Finset.not_disjoint_iff.mpr ⟨i, hiP, hi⟩
        exact hcore P hP ((hI.sub P hP).trans (hcl P hP hmeet))
      refine ⟨Cfg n, inferInstance, zproj n, card_cfg n, zproj_isRes n, atomic_zproj n,
        fun z X hX => ?_⟩
      exact commute_zproj (fun i hi => hX _ (Gen.z (hfree i hi) hi)) z

end I1FFam
