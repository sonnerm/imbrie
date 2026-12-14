import imbrie.I1FFam
import imbrie.I1FRun
import imbrie.I1FTens

/-!
# I1FBirth: the invariant of Lemma C across a birth (IS 4.4, "Strong step")

Part of the proof of W11 (`i1_structure.md` 4.4) for every model of `I1FRun` (log
`imbrie/I1F_log.md`).

* `atoms_commute`: the atoms of the reference commute pairwise (Lemma Dec on all of `Λ` and the
  Corollary "the algebra is abelian", IS 4.3);
* `K_*`: the facts about `K_B^{ph} = Σ_{assigned}` used by (I0)–(I2) for the new core, item by item
  as in IS 4.4 l.516–538 (assigned atoms, absorbed tables, assigned pending records);
* `blockForm_birth`: (I3) for the new core, IS 4.4 l.540–548: Lemma Dec on the units of `S ∖ B`,
  the compression of `K_B` to `ℋ_B` at each context, the spectral decomposition of each block, and
  the gate (G);
* `inv_birth`: the invariant after a birth.
-/

set_option autoImplicit false

noncomputable section

namespace I1FBirth

open MBL I1FTens I1FRun I1FFam

variable {L : ℕ}

theorem loc_univ (X : Op L) : Loc Finset.univ X := fun j hj => absurd (Finset.mem_univ j) hj

theorem closed_univ (s : St L) : Closed s Finset.univ := fun _ _ _ => Finset.subset_univ _

theorem mem_free {s : St L} {i : Fin L} : i ∈ free s ↔ ∀ P ∈ cores s, i ∉ P.B := by
  simp [free]

section Atoms
variable {par : Params} {s : St L}

/-- An atom of the reference is a function of the units of every set of sites. -/
theorem atom_comm (hI : Inv par s) {a : Atom L} (ha : a ∈ atoms s) (n : Finset (Fin L)) :
    Comm s n a.val := by
  intro G hG
  cases hG with
  | z hi hn => exact hI.aZ a ha _ hi
  | k hP hn hχ => exact hI.aK a ha _ hP
  | c hP hn hχ hj =>
    exact (hI.acol a ha _ hP hχ).commute (loc_Zs _)
      (Finset.disjoint_singleton_right.mpr fun h => (Finset.mem_compl.mp h) hj)

/-- **The atoms of the reference commute pairwise** (IS 4.3, Corollary of Lemma Dec). -/
theorem atoms_commute (hI : Inv par s) :
    ∀ a ∈ atoms s, ∀ a' ∈ atoms s, Commute a.val a'.val := by
  obtain ⟨ι, _, E, -, hres, hat, hbic⟩ :=
    fam_exists hI Finset.univ.card Finset.univ le_rfl (closed_univ s)
  intro a ha a' ha'
  exact I1FEmb.commute_of_atomic hres hat (loc_univ _) (loc_univ _)
    (fun z => hbic z _ (atom_comm hI ha _)) (fun z => hbic z _ (atom_comm hI ha' _))

end Atoms

/-! ## The new table -/

section Birth
variable {par : Params} {s : St L} (b : Birth L)

/-- The summands of `K_B^{ph}`. -/
def items : List (Op L) :=
  ((atoms s).filter b.asg).map Atom.val ++
    ((cores s).filter fun P => !decide (Disjoint P.S b.B)).map Core.K ++ b.pend

theorem K_eq_items : b.K s = (items (s := s) b).sum := by
  simp [Birth.K, items, List.sum_append, add_assoc]

theorem mem_items {R : Op L} (hR : R ∈ items (s := s) b) :
    (∃ a ∈ atoms s, b.asg a = true ∧ R = a.val) ∨
      (∃ P ∈ cores s, ¬ Disjoint P.S b.B ∧ R = P.K) ∨ R ∈ b.pend := by
  simp only [items, List.mem_append, List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_false_iff_not] at hR
  rcases hR with (⟨a, ⟨ha, hasg⟩, rfl⟩ | ⟨P, ⟨hP, hdis⟩, rfl⟩) | hR
  · exact Or.inl ⟨a, ha, hasg, rfl⟩
  · exact Or.inr (Or.inl ⟨P, hP, hdis, rfl⟩)
  · exact Or.inr (Or.inr hR)

variable {b}

theorem K_herm (hI : Inv par s) (hH : HermInv s) (hb : b.OK s par) : star (b.K s) = b.K s := by
  rw [K_eq_items]
  refine herm_sum_list _ fun R hR => ?_
  rcases mem_items b hR with ⟨a, ha, -, rfl⟩ | ⟨P, hP, -, rfl⟩ | hR
  · exact hI.a_herm a ha
  · exact hI.K_herm P hP
  · exact hH.recs R (hb.pend R hR).1

theorem K_loc (hI : Inv par s) (hb : b.OK s par) : Loc b.S (b.K s) := by
  rw [K_eq_items]
  refine loc_list_sum _ fun R hR => ?_
  rcases mem_items b hR with ⟨a, ha, hasg, rfl⟩ | ⟨P, hP, hdis, rfl⟩ | hR
  · exact (hI.a_loc a ha).mono (hb.asg_in a ha hasg)
  · exact (hI.K_loc P hP).mono (hb.absorbed P hP hdis).2
  · exact (hb.pend R hR).2.mono hb.sub

theorem K_Z (hI : Inv par s) (hb : b.OK s par) {i : Fin L} (hi : i ∈ free s) (hiB : i ∉ b.B) :
    Commute (b.K s) (Zs i) := by
  rw [K_eq_items]
  refine Commute.list_sum_left _ _ fun R hR => ?_
  rcases mem_items b hR with ⟨a, ha, -, rfl⟩ | ⟨P, hP, -, rfl⟩ | hR
  · exact hI.aZ a ha i hi
  · exact hI.KZ P hP i hi
  · exact (hb.pend R hR).2.commute (loc_Zs i) (Finset.disjoint_singleton_right.mpr hiB)

theorem K_KP (hI : Inv par s) (hb : b.OK s par) {P : Core L} (hP : P ∈ cores s)
    (hdis : Disjoint P.S b.B) : Commute (b.K s) P.K := by
  rw [K_eq_items]
  refine Commute.list_sum_left _ _ fun R hR => ?_
  rcases mem_items b hR with ⟨a, ha, -, rfl⟩ | ⟨τ, hτ, -, rfl⟩ | hR
  · exact hI.aK a ha P hP
  · exact hI.KK τ hτ P hP
  · exact (hb.pend R hR).2.commute (hI.K_loc P hP) hdis.symm

theorem K_triv (hI : Inv par s) (hb : b.OK s par) {P : Core L} (hP : P ∈ cores s)
    (hdis : Disjoint P.S b.B) (hχ : P.χ = 0) : Loc P.Bᶜ (b.K s) := by
  rw [K_eq_items]
  refine loc_list_sum _ fun R hR => ?_
  rcases mem_items b hR with ⟨a, ha, -, rfl⟩ | ⟨τ, hτ, hτdis, rfl⟩ | hR
  · exact hI.acol a ha P hP hχ
  · refine hI.Ktriv P hP τ hτ (fun he => hτdis (he ▸ hdis)) (Or.inl hχ)
  · exact (hb.pend R hR).2.mono fun j hj => Finset.mem_compl.mpr fun hjP =>
      Finset.disjoint_left.mp hdis (hI.sub P hP hjP) hj

theorem atom_K (hI : Inv par s) (hb : b.OK s par) {a : Atom L} (ha : a ∈ atoms s)
    (hasg : b.asg a = false) : Commute a.val (b.K s) := by
  rw [K_eq_items]
  refine Commute.list_sum_right _ _ fun R hR => ?_
  rcases mem_items b hR with ⟨a', ha', -, rfl⟩ | ⟨τ, hτ, -, rfl⟩ | hR
  · exact atoms_commute hI a ha a' ha'
  · exact hI.aK a ha τ hτ
  · exact (hI.a_loc a ha).commute (hb.pend R hR).2 (hb.unasg_out a ha hasg)

/-! ## The register after the birth -/

theorem mem_cores_apply {P : Core L} :
    P ∈ cores (b.apply s) ↔ (P ∈ cores s ∧ Disjoint P.S b.B) ∨ P = b.core s := by
  rw [cores_apply, List.mem_append, List.mem_filter, List.mem_singleton, decide_eq_true_iff]

theorem mem_atoms_apply {a : Atom L} : a ∈ atoms (b.apply s) ↔ a ∈ atoms s ∧ b.asg a = false := by
  rw [atoms_apply, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true]

theorem mem_free_apply (hb : b.OK s par) {i : Fin L} :
    i ∈ free (b.apply s) ↔ i ∈ free s ∧ i ∉ b.B := by
  rw [mem_free, mem_free]
  constructor
  · intro h
    have hiB : i ∉ b.B := h (b.core s) (mem_cores_apply.mpr (Or.inr rfl))
    refine ⟨fun P hP hiP => ?_, hiB⟩
    by_cases hdis : Disjoint P.S b.B
    · exact h P (mem_cores_apply.mpr (Or.inl ⟨hP, hdis⟩)) hiP
    · exact hiB ((hb.absorbed P hP hdis).1 hiP)
  · rintro ⟨h, hiB⟩ P hP
    rcases mem_cores_apply.mp hP with ⟨hP, -⟩ | rfl
    · exact h P hP
    · exact hiB

/-- A surviving core keeps the units inside its guard. -/
theorem bicomm_surv (hI : Inv par s) (hb : b.OK s par) {P : Core L} (hP : P ∈ cores s)
    (hdis : Disjoint P.S b.B) {E : Op L} (hE : Bicomm s (P.S \ P.B) E) :
    Bicomm (b.apply s) (P.S \ P.B) E := by
  refine bicomm_congr (fun i hi => ?_) (fun P0 hP0 => ?_) hE
  · rw [mem_free_apply hb]
    exact ⟨fun h => ⟨h, fun hiB => Finset.disjoint_left.mp hdis (Finset.mem_sdiff.mp hi).1 hiB⟩,
      fun h => h.1⟩
  · rw [mem_cores_apply]
    obtain ⟨x, hx⟩ := hb.ne
    constructor
    · intro hP0c
      refine Or.inl ⟨hP0c, ?_⟩
      have hne : P0 ≠ P := by
        rintro rfl
        obtain ⟨y, hy⟩ := hI.ne P0 hP0c
        exact (Finset.mem_sdiff.mp (hP0 hy)).2 hy
      obtain ⟨y, hy⟩ := hI.ne P0 hP0c
      rcases geo_sym hI hP0c hP hne with h | h | h
      · exact absurd (Finset.mem_sdiff.mp (hP0 hy)).1
          (Finset.disjoint_left.mp h (hI.sub P0 hP0c hy))
      · exact hdis.mono_left (h.trans Finset.sdiff_subset)
      · exact absurd hy (Finset.mem_sdiff.mp (h (Finset.mem_sdiff.mp (hP0 hy)).1)).2
    · rintro (⟨h, -⟩ | rfl)
      · exact h
      · exact absurd (Finset.mem_sdiff.mp (hP0 hx)).1
          (Finset.disjoint_left.mp hdis.symm hx)

/-- The units of `S ∖ B` are the same before and after the birth. -/
theorem bicomm_new (hI : Inv par s) (hb : b.OK s par) {E : Op L} (hE : Bicomm s (b.S \ b.B) E) :
    Bicomm (b.apply s) (b.S \ b.B) E := by
  refine bicomm_congr (fun i hi => ?_) (fun P0 hP0 => ?_) hE
  · rw [mem_free_apply hb]
    exact ⟨fun h => ⟨h, (Finset.mem_sdiff.mp hi).2⟩, fun h => h.1⟩
  · rw [mem_cores_apply]
    obtain ⟨x, hx⟩ := hb.ne
    constructor
    · intro hP0c
      refine Or.inl ⟨hP0c, ?_⟩
      by_contra hdis
      obtain ⟨z, hz⟩ := hI.ne P0 hP0c
      exact (Finset.mem_sdiff.mp (hP0 hz)).2 ((hb.absorbed P0 hP0c hdis).1 hz)
    · rintro (⟨h, -⟩ | rfl)
      · exact h
      · exact absurd hx (Finset.mem_sdiff.mp (hP0 hx)).2

/-- A core inside `S ∖ B` survives the birth. -/
theorem surv_of_inside (hI : Inv par s) (hb : b.OK s par) {P0 : Core L} (hP0 : P0 ∈ cores s)
    (hn : P0.B ⊆ b.S \ b.B) : Disjoint P0.S b.B := by
  by_contra hdis
  obtain ⟨z, hz⟩ := hI.ne P0 hP0
  exact (Finset.mem_sdiff.mp (hn hz)).2 ((hb.absorbed P0 hP0 hdis).1 hz)

/-- **(I3) for the new core** (IS 4.4 l.540–548): a block form of `K_B` over `(B, S ∖ B)` whose
contexts are functions of the units of `S ∖ B`, with all gaps `> g_B` if `χ_B ≠ 0`. -/
theorem blockForm_birth (hI : Inv par s) (hH : HermInv s) (hb : b.OK s par) :
    ∃ bf : BlockForm b.B (b.S \ b.B) (b.K s),
      (∀ y, Bicomm s (b.S \ b.B) (bf.E y)) ∧
      (b.χ ≠ 0 → ∀ y a a', a ≠ a' → b.g < |bf.lam y a - bf.lam y a'|) := by
  classical
  have hcl : Closed s (b.S \ b.B) := by
    intro P0 hP0 hmeet
    by_cases hdis : Disjoint P0.S b.B
    · rcases hb.surviving P0 hP0 hdis with h | h
      · exact h
      · exact absurd ((h.mono_left (hI.sub P0 hP0)).mono_right Finset.sdiff_subset) hmeet
    · exact absurd (Finset.disjoint_of_subset_left (hb.absorbed P0 hP0 hdis).1
        Finset.disjoint_sdiff) hmeet
  obtain ⟨ι, hι, E', hcard, hres, hat, hbic⟩ := fam_exists hI _ (b.S \ b.B) le_rfl hcl
  -- `K_B` is a function of the units of `S ∖ B` (by (I1) for the new core)
  have hKc : Comm s (b.S \ b.B) (b.K s) := by
    intro G hG
    cases hG with
    | z hi hn => exact K_Z hI hb hi (Finset.mem_sdiff.mp hn).2
    | k hP hn hχ => exact K_KP hI hb hP (surv_of_inside hI hb hP hn)
    | c hP hn hχ hj =>
      exact (K_triv hI hb hP (surv_of_inside hI hb hP hn) hχ).commute (loc_Zs _)
        (Finset.disjoint_singleton_right.mpr fun h => (Finset.mem_compl.mp h) hj)
  have hKE : ∀ z, Commute (b.K s) (E' z) := fun z => hbic z _ hKc
  -- the compression of `K_B` at each context
  have hKloc : Loc ((b.S \ b.B) ∪ b.B) (b.K s) := by
    rw [Finset.sdiff_union_of_subset hb.sub]
    exact K_loc hI hb
  choose k hk using fun z => (hat z).compress_herm hKloc (K_herm hI hH hb) Finset.sdiff_disjoint
  have hKsum : b.K s = ∑ z, E' z * k z := by
    calc b.K s = (∑ z, E' z) * b.K s := by rw [hres.sum, one_mul]
      _ = ∑ z, E' z * b.K s * E' z := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [mul_assoc, (hKE z).eq, ← mul_assoc, hres.idem]
      _ = ∑ z, E' z * k z := Finset.sum_congr rfl fun z _ => (hk z).2.2.1
  -- the spectral decomposition of each block on `ℋ_B`
  choose F lam hF using fun z => I1FEmbZ.exists_res_on (hk z).1 (hk z).2.1
  have hcardc : Fintype.card (I1FEmb.Cfg (b.S \ b.B)) = Fintype.card ι := by rw [card_cfg, hcard]
  let e : I1FEmb.Cfg (b.S \ b.B) ≃ ι := Fintype.equivOfCardEq hcardc
  have hEres : I1FCalc.IsRes (fun y => E' (e y)) :=
    ⟨fun y => hres.idem _, fun y y' h => hres.orth _ _ (e.injective.ne h),
      by rw [Equiv.sum_comp e E']; exact hres.sum⟩
  have heq : b.K s = ∑ y, ∑ a, (lam (e y) a : ℂ) • (F (e y) a * E' (e y)) := by
    rw [hKsum, ← Equiv.sum_comp e (fun z => E' z * k z)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [(hF (e y)).2.2, I1FCalc.resOp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_smul_comm, ((hat (e y)).loc.commute ((hF (e y)).1 a).loc Finset.sdiff_disjoint).eq]
  let bf : BlockForm b.B (b.S \ b.B) (b.K s) :=
    { E := fun y => E' (e y), F := fun y => F (e y), lam := fun y => lam (e y),
      E_atomic := fun y => hat (e y), E_res := hEres, F_atomic := fun y => (hF (e y)).1,
      F_res := fun y => (hF (e y)).2.1, eq := heq }
  refine ⟨bf, fun y => hbic (e y), fun hχ y a a' haa => ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  have h1 := I1Gate.one_le_gateSum (pGate b.B (b.S \ b.B)) hb.g_pos bf.lam haa hcon
  have h2 : b.χ = par.ϑ (I1Gate.gateSum (pGate b.B (b.S \ b.B)) b.g bf.lam) := hb.gate bf
  rw [par.ϑ_zero _ ((half_le_self (zero_le_one : (0 : ℝ) ≤ 1)).trans h1)] at h2
  exact hχ h2

/-- **The invariant after a birth** (IS 4.4, "Strong step"). -/
theorem inv_birth (hI : Inv par s) (hH : HermInv s) (hb : b.OK s par) : Inv par (b.apply s) := by
  have hC : ∀ P : Core L, P ∈ cores (b.apply s) ↔
      (P ∈ cores s ∧ Disjoint P.S b.B) ∨ P = b.core s := fun P => mem_cores_apply
  have hout : ∀ {a : Atom L}, a ∈ atoms s → b.asg a = false → Loc b.Bᶜ a.val := by
    intro a ha hasg
    exact (hI.a_loc a ha).mono fun j hj => Finset.mem_compl.mpr fun hjB =>
      Finset.disjoint_left.mp (hb.unasg_out a ha hasg) hj hjB
  refine ⟨?geo, ?sub, ?ne, ?gpos, ?gate, ?Kh, ?Kl, ?ah, ?al, ?ab, ?KK, ?Kt, ?KZ, ?aZ, ?aK, ?acol,
    ?aold, ?blk⟩
  case geo =>
    rw [cores_apply, List.pairwise_append]
    refine ⟨hI.geo.filter _, List.pairwise_singleton _ _, fun P hP C hC' => ?_⟩
    rw [List.mem_singleton] at hC'
    subst hC'
    obtain ⟨hPc, hdis⟩ := List.mem_filter.mp hP
    rcases hb.surviving P hPc (of_decide_eq_true hdis) with h | h
    · exact Or.inr h
    · exact Or.inl h
  case sub =>
    intro P hP
    rcases (hC P).mp hP with ⟨hP, -⟩ | rfl
    · exact hI.sub P hP
    · exact hb.sub
  case ne =>
    intro P hP
    rcases (hC P).mp hP with ⟨hP, -⟩ | rfl
    · exact hI.ne P hP
    · exact hb.ne
  case gpos =>
    intro P hP
    rcases (hC P).mp hP with ⟨hP, -⟩ | rfl
    · exact hI.g_pos P hP
    · exact hb.g_pos
  case gate =>
    intro P hP
    rcases (hC P).mp hP with ⟨hP, -⟩ | rfl
    · exact hI.gate P hP
    · exact hb.gate
  case Kh =>
    intro P hP
    rcases (hC P).mp hP with ⟨hP, -⟩ | rfl
    · exact hI.K_herm P hP
    · exact K_herm hI hH hb
  case Kl =>
    intro P hP
    rcases (hC P).mp hP with ⟨hP, -⟩ | rfl
    · exact hI.K_loc P hP
    · exact K_loc hI hb
  case ah => exact fun a ha => hI.a_herm a (mem_atoms_apply.mp ha).1
  case al => exact fun a ha => hI.a_loc a (mem_atoms_apply.mp ha).1
  case ab =>
    intro a ha hbare
    obtain ⟨ha, hasg⟩ := mem_atoms_apply.mp ha
    obtain ⟨hval, hsupp⟩ := hI.a_bare a ha hbare
    exact ⟨hval, fun i hi => (mem_free_apply hb).mpr ⟨hsupp hi, fun hiB =>
      Finset.disjoint_left.mp (hb.unasg_out a ha hasg) hi hiB⟩⟩
  case KK =>
    intro P hP P' hP'
    rcases (hC P).mp hP with ⟨hP, hd⟩ | rfl <;> rcases (hC P').mp hP' with ⟨hP', hd'⟩ | rfl
    · exact hI.KK P hP P' hP'
    · exact (K_KP hI hb hP hd).symm
    · exact K_KP hI hb hP' hd'
    · exact Commute.refl _
  case Kt =>
    intro P hP P' hP' hne hcond
    rcases (hC P).mp hP with ⟨hP, hd⟩ | rfl <;> rcases (hC P').mp hP' with ⟨hP', hd'⟩ | rfl
    · exact hI.Ktriv P hP P' hP' hne hcond
    · rcases hcond with hχ | hdisS
      · exact K_triv hI hb hP hd hχ
      · exact (K_loc hI hb).mono fun j hj => Finset.mem_compl.mpr fun hjB =>
          Finset.disjoint_left.mp hdisS hj hjB
    · exact (hI.K_loc P' hP').mono fun j hj => Finset.mem_compl.mpr fun hjB =>
        Finset.disjoint_left.mp hd' hj hjB
    · exact absurd rfl hne
  case KZ =>
    intro P hP i hi
    obtain ⟨hi, hiB⟩ := (mem_free_apply hb).mp hi
    rcases (hC P).mp hP with ⟨hP, -⟩ | rfl
    · exact hI.KZ P hP i hi
    · exact K_Z hI hb hi hiB
  case aZ =>
    exact fun a ha i hi => hI.aZ a (mem_atoms_apply.mp ha).1 i ((mem_free_apply hb).mp hi).1
  case aK =>
    intro a ha P hP
    obtain ⟨ha, hasg⟩ := mem_atoms_apply.mp ha
    rcases (hC P).mp hP with ⟨hP, -⟩ | rfl
    · exact hI.aK a ha P hP
    · exact atom_K hI hb ha hasg
  case acol =>
    intro a ha P hP hχ
    obtain ⟨ha, hasg⟩ := mem_atoms_apply.mp ha
    rcases (hC P).mp hP with ⟨hP, -⟩ | rfl
    · exact hI.acol a ha P hP hχ
    · exact hout ha hasg
  case aold =>
    show (s.ref.filter b.keep ++ [Item.core (b.core s)]).Pairwise _
    rw [List.pairwise_append]
    refine ⟨hI.aold.filter _, List.pairwise_singleton _ _, fun x hx y hy a P hxa hyP => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    injection hyP with hP
    subst hP hxa
    obtain ⟨hxref, hkeep⟩ := List.mem_filter.mp hx
    have ha : a ∈ atoms s := List.mem_filterMap.mpr ⟨Item.atom a, hxref, rfl⟩
    have hasg : b.asg a = false := by simpa [Birth.keep] using hkeep
    exact hout ha hasg
  case blk =>
    intro P hP
    rcases (hC P).mp hP with ⟨hP, hd⟩ | rfl
    · obtain ⟨bf, hbic, hgap⟩ := hI.blk P hP
      exact ⟨bf, fun y => bicomm_surv hI hb hP hd (hbic y), hgap⟩
    · obtain ⟨bf, hbic, hgap⟩ := blockForm_birth hI hH hb
      exact ⟨bf, fun y => bicomm_new hI hb (hbic y), hgap⟩

end Birth

end I1FBirth
