import imbrie.I1OpStep
import imbrie.I1VFrame
import imbrie.I1UGate

/-!
# I1VCompose: frame facts in the form T4's birth step reads

Composition with worker T4 (`imbrie/I1UGate.lean`, log `I1U_log.md` §2.3, §5). Log:
`imbrie/I1V_log.md` §4–§5.

* T4's hypotheses from the frame facts: **(H4)** `H4_of_sep` (from (BS): the birth matrix flips no
  site off `B`; `commute_Zs_of_flips`); `cell_eq_clipS` (from `RSPart.partOf_stored` for a stored
  guard of a register whose stored cells do not meet); **(H5)** `ctxSplit_free`: the frame `S`
  splits as `W₁ · 1 · W₃` when every cell lies in the guard or misses it and no current core meets
  `S ∖ B` (every control is a free site), from (F-a) and (F-b) at the free sites.
* T4's step (c) (`phys_atom`, `phys_table` without `J1` and `IsStrong`): **`S_out`** (the frame after
  the step is `T · S` from (F-a), (BL) and the coarsening `Coarsen`), `phys_out_conj`,
  `phys_out_table`, `phys_out_atom` (with (S4)), `commute_Tall` ((S4) for a diagonal atom supported
  off every `B`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1VCompose

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpStep I1VFrame

variable {L : ℕ}

/-! ## The hypotheses (H4)–(H5) from the frame facts -/

section Compose
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))

/-- The guard `S` of a birth. -/
def tS {L' : ℕ} {bs' : List (PP.Iv × PP.Iv × PP.Iv)} (τ : TIx L' bs') : PP.Iv := (bs'.get τ.1).2.2

/-- An operator that flips no site off `Q` commutes with `Z_i` off `Q`. -/
theorem commute_Zs_of_flips {A : Op L} {Q : Finset (Fin L)} (h : BHFibers.flips A ⊆ Q) {i : Fin L}
    (hi : i ∉ Q) : Commute A (I1FTens.Zs i) := by
  show A * I1FTens.Zs i = I1FTens.Zs i * A
  rw [I1FTens.Zs_eq_diagonal]
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hA : A x y = 0
  · rw [hA, zero_mul, mul_zero]
  · have hxy : x i = y i := by
      by_contra hne
      exact hi (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, y, hA, hne⟩))
    rw [hxy, mul_comm]

/-- **(H4)** from (BS): the birth matrix commutes with `Z_i` on `S ∖ B` (indeed off `B`). -/
theorem H4_of_sep (hs : BirthSep P Z R' bs) (τ : TIx L bs) :
    ∀ i ∈ clip L (tS τ) \ clip L (tB τ), Commute (birthOp P Z (tC τ) (tB τ)) (I1FTens.Zs i) :=
  fun _ hi => commute_Zs_of_flips (hs.flips τ) (Finset.mem_sdiff.1 hi).2

/-- The new cell of a birth is the clip of its guard when the guard is a stored cell (and the stored
cells do not meet) and contains `B`. -/
theorem cell_eq_clipS (hd : R'.cells.Pairwise (fun c c' => ¬ c.Meets c')) (τ : TIx L bs)
    (hmem : tS τ ∈ R'.cells) (hBS : clip L (tB τ) ⊆ clip L (tS τ)) :
    (sPart L R').cell (sCell R' bs τ) = clip L (tS τ) := by
  unfold sCell sPart
  exact partOf_stored L R'.cells hd (tS τ) hmem _ (hBS (Finset.min'_mem _ τ.2))

end Compose

section Split

theorem S_eq_prod (X : PX.State L) :
    (X.S : Op L) = ((List.finRange X.part.n).map fun c => (X.gate c : Op L)).prod := by
  show (BHComponents.gates (X.part.parts X.gate)).val = _
  unfold BHComponents.gates PX.Partition.parts
  rw [I1VFrame.coe_list_prod, List.map_ofFn, List.map_ofFn, List.ofFn_eq_map]
  rfl

theorem gates_pairwise (X : PX.State L) (hA : FA X) :
    ((List.finRange X.part.n).map fun c => (X.gate c : Op L)).Pairwise Commute := by
  rw [List.pairwise_map]
  refine (List.nodup_finRange _).imp ?_
  intro a b hab
  exact BoundedMBL.commute_supported_disjoint (hA a) (hA b) (X.part.cell_disjoint hab)

theorem isU_coe (u : unitaryGroup (Config L) ℂ) : I1UGate.IsU (u : Op L) :=
  ⟨PX.star_mul_unitary u, PX.mul_star_unitary u⟩

/-- **(H5) when every control is a free site**: if every cell lies in the guard `Ss` or misses it, and no
current core meets `Ss ∖ Bs`, the frame splits as `W₁ · 1 · W₃` (`W₁` the gates of the cells in `Ss`,
commuting with every `Z_i` on `Ss ∖ Bs` by `FBf`; `W₃` the other gates), given (F-a). -/
theorem ctxSplit_free (X : PX.State L) (F : PP.Reg) (hA : FA X) (hB : FBf X F) {Bs Ss : Finset (Fin L)}
    (hunion : ∀ c, X.part.cell c ⊆ Ss ∨ Disjoint (X.part.cell c) Ss)
    (hfree : ∀ i ∈ Ss \ Bs, ∀ P ∈ F.cores, i ∉ clip L P.iv) :
    I1UGate.CtxSplit (X.S : Op L) Bs Ss := by
  let p : Fin X.part.n → Bool := fun c => decide (X.part.cell c ⊆ Ss)
  let l1 := (List.finRange X.part.n).filter p
  let l3 := (List.finRange X.part.n).filter fun c => !p c
  have hperm : List.Perm ((l1 ++ l3).map (fun c => (X.gate c : Op L)))
      ((List.finRange X.part.n).map (fun c => (X.gate c : Op L))) :=
    (List.filter_append_perm p _).map _
  have hV : (X.S : Op L) = (l1.map X.gate).prod.val * (l3.map X.gate).prod.val := by
    rw [S_eq_prod, hperm.symm.prod_eq' (gates_pairwise X hA), List.map_append, List.prod_append,
      I1VFrame.coe_list_prod, I1VFrame.coe_list_prod, List.map_map, List.map_map]
    rfl
  refine ⟨(l1.map X.gate).prod.val, 1, (l3.map X.gate).prod.val, by rw [hV, mul_one],
    isU_coe _, ?_, ?_, I1UGate.isU_one, I1FTens.loc_one _, isU_coe _, ?_⟩
  · refine PX.list_prod_supported _ fun V hV => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hV
    have hc' : X.part.cell c ⊆ Ss := of_decide_eq_true (List.mem_filter.1 hc).2
    exact (hA c).mono hc'
  · intro i hi
    rw [I1VFrame.coe_list_prod]
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hu
    exact hB c i (hfree i hi)
  · refine PX.list_prod_supported _ fun V hV => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hV
    have hc' : ¬ X.part.cell c ⊆ Ss := by
      have := (List.mem_filter.1 hc).2
      simpa [p] using this
    have hdis : Disjoint (X.part.cell c) Ss := (hunion c).resolve_left hc'
    exact (hA c).mono (fun x hx => Finset.mem_compl.2 (Finset.disjoint_left.1 hdis hx))

end Split

/-! ## The frame after a strong step, from (F-a), (BL) and the coarsening (for T4's `phys_atom`, `phys_table`) -/

section StepFrame
variable (P : PX.Params) (D : Diag L) (Z : GState L) (R' : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))

/-- (S1) for the step: every old cell lies in a new cell. -/
def Coarsen : Prop := ∀ c, ∃ c', Z.st.part.cell c ⊆ (sPart L R').cell c'

theorem prod_oldGates' (hA : FA Z.st) (hco : Coarsen Z R') :
    (List.ofFn (stepData P D Z R' bs).oldGates).prod = Z.st.S := by
  have hS : Z.st.S = (List.ofFn Z.st.gate).prod := by
    unfold State.S BHComponents.gates PX.Partition.parts
    rw [List.map_ofFn]
    rfl
  rw [hS]
  show (List.ofFn fun c' => (((List.finRange Z.st.part.n).filter fun c =>
        decide (Z.st.part.cell c ⊆ (sPart L R').cell c')).map Z.st.gate).prod).prod =
      (List.ofFn Z.st.gate).prod
  have e1 : (List.ofFn fun c' => (((List.finRange Z.st.part.n).filter fun c =>
        Z.st.part.cell c ⊆ (sPart L R').cell c').map Z.st.gate).prod).prod =
      ((List.ofFn fun c' => (List.finRange Z.st.part.n).filter fun c =>
        decide (Z.st.part.cell c ⊆ (sPart L R').cell c')).flatten.map Z.st.gate).prod := by
    rw [List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
    rfl
  rw [e1, List.ofFn_eq_map (f := Z.st.gate)]
  have hperm := PX.perm_flatten_filter (List.finRange Z.st.part.n)
    (fun c' c => decide (Z.st.part.cell c ⊆ (sPart L R').cell c')) (by
      intro c _
      obtain ⟨c', hc'⟩ := hco c
      refine ⟨c', by simpa using hc', ?_⟩
      intro c2 hc2
      have hc3 : Z.st.part.cell c ⊆ (sPart L R').cell c2 := by simpa using hc2
      by_contra hne
      obtain ⟨x, hx⟩ := Z.st.part.cell_nonempty c
      exact Finset.disjoint_left.1 ((sPart L R').cell_disjoint hne) (hc3 hx) (hc' hx))
  refine ((hperm.map Z.st.gate).symm.prod_eq' ?_).symm
  rw [List.pairwise_map]
  refine (List.nodup_finRange _).imp ?_
  intro a b hab
  exact Subtype.ext (BoundedMBL.commute_supported_disjoint (hA a) (hA b)
    (Z.st.part.cell_disjoint hab)).eq

/-- **The frame after the step is `T · S`** (PX's `out_S` without `J1` and `IsStrong`: (F-a) of the
intermediate state, (BL) (each `T_{c′}` on its cell) and the coarsening suffice). -/
theorem S_out (hA : FA Z.st) (hl : BirthLoc P Z R' bs) (hco : Coarsen Z R') :
    (stepData P D Z R' bs).out.st.S = (stepData P D Z R' bs).Tall * Z.st.S := by
  have h1 : (stepData P D Z R' bs).out.st.S = (List.ofFn fun c' =>
      (stepData P D Z R' bs).T c' * (stepData P D Z R' bs).oldGates c').prod := by
    unfold State.S BHComponents.gates PX.Partition.parts
    rw [List.map_ofFn]
    rfl
  have h2 : (stepData P D Z R' bs).Tall = (List.ofFn (stepData P D Z R' bs).T).prod := by
    unfold StrongData.Tall BHComponents.gates PX.Partition.parts
    rw [List.map_ofFn]
    rfl
  rw [h1, h2, ← prod_oldGates' P D Z R' bs hA hco]
  apply PX.list_prod_ofFn_mul
  intro i j hij
  exact Subtype.ext (BoundedMBL.commute_supported_disjoint
    (oldGates_supp' Z hA (stepData P D Z R' bs).toStrongData i) (T_supp P D Z R' bs hl j)
    ((sPart L R').cell_disjoint hij.ne)).eq

/-- **A carried operator keeps its physical value** (FR Lemma F (ii)). -/
theorem phys_out_conj (hA : FA Z.st) (hl : BirthLoc P Z R' bs) (hco : Coarsen Z R') (F : Op L) :
    phys (stepData P D Z R' bs).out.st
        (((stepData P D Z R' bs).Tall : Op L) * F * star ((stepData P D Z R' bs).Tall : Op L)) =
      phys Z.st F := by
  show I1OpPhys.phys _ _ = I1OpPhys.phys _ _
  unfold I1OpPhys.phys
  rw [S_out P D Z R' bs hA hl hco, Submonoid.coe_mul]
  exact I1OpPhys.conj_phys _ _ _ (PX.star_mul_unitary _)

/-- **A new table's physical value is that of its table sum** (`K_B^{ph} = Σ_{assigned} Φ`). -/
theorem phys_out_table (hA : FA Z.st) (hl : BirthLoc P Z R' bs) (hco : Coarsen Z R')
    (τ : (stepData P D Z R' bs).tIdx) :
    phys (stepData P D Z R' bs).out.st ((stepData P D Z R' bs).out.st.atom (.inr τ)).op =
      phys Z.st ((stepData P D Z R' bs).Atab τ) :=
  phys_out_conj P D Z R' bs hA hl hco _

/-- **An unassigned atom keeps its physical value** when `T` commutes with it ((S4)). -/
theorem phys_out_atom (hA : FA Z.st) (hl : BirthLoc P Z R' bs) (hco : Coarsen Z R')
    (j : {j // (stepData P D Z R' bs).asgA j = none})
    (hc : Commute ((stepData P D Z R' bs).Tall : Op L) (Z.st.atom j.1).op) :
    phys (stepData P D Z R' bs).out.st ((stepData P D Z R' bs).out.st.atom (.inl j)).op =
      phys Z.st (Z.st.atom j.1).op := by
  have h := phys_out_conj P D Z R' bs hA hl hco (Z.st.atom j.1).op
  rw [PX.conj_of_commute _ hc] at h
  exact h

/-- (S4) from the frame facts: `T` commutes with a diagonal operator supported off every `B` of the
clock. -/
theorem commute_Tall {d : Op L} (hd : d.IsDiag) {X : Finset (Fin L)} (hX : MFI.SupportedOn X d)
    (hdis : ∀ τ : TIx L bs, Disjoint X (clip L (tB τ))) :
    Commute ((stepData P D Z R' bs).Tall : Op L) d := by
  unfold StrongData.Tall BHComponents.gates
  rw [I1VFrame.coe_list_prod]
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu
  obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hy
  show Commute ((stepData P D Z R' bs).T c' : Op L) d
  rw [T_eq P D Z R' bs c']
  split_ifs with hex
  · unfold sRot
    exact controlled_commute_diag (hdis _) _ d hd hX
  · exact Commute.one_left _

end StepFrame

end I1VCompose
