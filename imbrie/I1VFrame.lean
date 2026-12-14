import imbrie.I1FTens
import imbrie.I1WHerm
import imbrie.I1OpPhys
import imbrie.I1OpStep
import imbrie.RSGated

/-!
# I1VFrame: the frame of the completed formal run, at a state and through one step (T3-1, part 1)

* `phys X F = S^*FS` (`I1OpPhys.phys`) is a unital `*`-homomorphism (`phys_mul`, `phys_add`, `phys_sub`,
  `phys_smul`, `phys_star`, `phys_sum`, `phys_comm`).
* `wproj z = |z⟩⟨z|` and `diag_eq_sum`.
* The three frame facts as predicates of a state: **`FA`** (F-a: every gate `S_c` supported on its
  cell), **`FC`** (F-c: every atom and table diagonal in the working frame), **`FBf`** (F-b at free
  sites: every gate commutes with `Z_i` at every site in no current core of the register).
* The strong step: **`FA_opStep`** under (BL) `BirthLoc`; **`FC_opStep`** under (BL) and (BS)
  `BirthSep` with Hermitian items (`I1WHerm`); **`FBf_opStep`**: no hypothesis.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace I1VFrame

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpStep

variable {L : ℕ}

/-- The physical value `S^* F S`. -/
abbrev phys (X : PX.State L) (F : Op L) : Op L := I1OpPhys.phys X F

theorem S_star_mul (X : PX.State L) : star (X.S : Op L) * (X.S : Op L) = 1 :=
  PX.star_mul_unitary X.S

theorem S_mul_star (X : PX.State L) : (X.S : Op L) * star (X.S : Op L) = 1 :=
  PX.mul_star_unitary X.S

theorem phys_def (X : PX.State L) (F : Op L) :
    phys X F = star (X.S : Op L) * F * (X.S : Op L) := rfl

theorem phys_mul (X : PX.State L) (A B : Op L) : phys X (A * B) = phys X A * phys X B := by
  simp only [phys_def]
  calc star (X.S : Op L) * (A * B) * (X.S : Op L)
      = star (X.S : Op L) * A * ((X.S : Op L) * star (X.S : Op L)) * B * (X.S : Op L) := by
        rw [S_mul_star, mul_one]; simp only [mul_assoc]
    _ = star (X.S : Op L) * A * (X.S : Op L) * (star (X.S : Op L) * B * (X.S : Op L)) := by
        simp only [mul_assoc]

theorem phys_add (X : PX.State L) (A B : Op L) : phys X (A + B) = phys X A + phys X B := by
  simp only [phys_def, mul_add, add_mul]

theorem phys_sub (X : PX.State L) (A B : Op L) : phys X (A - B) = phys X A - phys X B := by
  simp only [phys_def, mul_sub, sub_mul]

theorem phys_smul (X : PX.State L) (c : ℂ) (A : Op L) : phys X (c • A) = c • phys X A := by
  simp only [phys_def, mul_smul_comm, smul_mul_assoc]

theorem phys_star (X : PX.State L) (A : Op L) : phys X (star A) = star (phys X A) := by
  simp only [phys_def, star_mul, star_star, mul_assoc]

theorem phys_sum {ι : Type*} (s : Finset ι) (X : PX.State L) (f : ι → Op L) :
    phys X (∑ i ∈ s, f i) = ∑ i ∈ s, phys X (f i) := by
  simp only [phys_def, Finset.mul_sum, Finset.sum_mul]

theorem phys_comm (X : PX.State L) (A B : Op L) :
    phys X (PX.comm A B) = PX.comm (phys X A) (phys X B) := by
  unfold PX.comm
  rw [phys_sub, phys_mul, phys_mul]

/-! ## The working-frame coordinate projectors and the physical projectors -/

/-- `|z⟩⟨z|` in the working frame. -/
def wproj (z : Config L) : Op L := diagonal fun s => if s = z then 1 else 0

/-- A diagonal operator is the sum of its entries times the coordinate projectors. -/
theorem diag_eq_sum {d : Op L} (hd : d.IsDiag) : d = ∑ z, d z z • wproj z := by
  conv_lhs => rw [← hd.diagonal_diag]
  unfold wproj
  ext s t
  rw [Matrix.sum_apply]
  simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diag]
  by_cases hst : s = t
  · subst hst
    simp
  · simp [hst]

/-! ## The frame facts at a state -/

/-- **(F-a)**: every gate of the frame `S = ∏_c S_c` is supported on its cell. -/
def FA (X : PX.State L) : Prop := ∀ c, MFI.SupportedOn (X.part.cell c) (X.gate c : Op L)

/-- **(F-c)**: the reference is diagonal in the working frame (tables included). -/
def FC (X : PX.State L) : Prop := ∀ j, (X.atom j).op.IsDiag

/-- **(F-b), free sites**: every gate commutes with `Z_i` at every site `i` in no core of the
register `F`. -/
def FBf (X : PX.State L) (F : PP.Reg) : Prop :=
  ∀ c (i : Fin L), (∀ P ∈ F.cores, i ∉ clip L P.iv) → Commute (X.gate c : Op L) (I1FTens.Zs i)

theorem coe_list_prod (l : List (unitaryGroup (Config L) ℂ)) :
    (l.prod).val = (l.map Subtype.val).prod := by
  induction l with
  | nil => simp
  | cons u l ih => simp [ih]

/-- The frame commutes with an operator that every gate commutes with. -/
theorem S_commute (X : PX.State L) {A : Op L} (h : ∀ c, Commute (X.gate c : Op L) A) :
    Commute (X.S : Op L) A := by
  have hS : (X.S : Op L) = ((List.ofFn X.gate).map Subtype.val).prod := by
    show (BHComponents.gates (X.part.parts X.gate)).val = _
    unfold BHComponents.gates PX.Partition.parts
    rw [coe_list_prod, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    rfl
  rw [hS]
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hu
  exact h c

theorem Zs_isDiag (i : Fin L) : (I1FTens.Zs i).IsDiag := by
  rw [I1FTens.Zs_eq_diagonal]
  exact isDiag_diagonal _

/-! ## The strong step: when it keeps the three facts -/

section Step
variable (P : PX.Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
  (bs : List (PP.Iv × PP.Iv × PP.Iv))

/-- **(BL) the births of a clock are local**: for every birth whose quantum interval meets `Λ`,
`B ∩ Λ` lies in its new cell and the birth matrix `K_B` (RS G5) is supported on that cell. -/
def BirthLoc : Prop :=
  ∀ τ : TIx L bs, clip L (tB τ) ⊆ (sPart L R').cell (sCell R' bs τ) ∧
    MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ)) (birthOp P Z (tC τ) (tB τ))

/-- **(BS) the births of a clock are separated**: distinct new cells, every assignable atom and
pending record is assignable to one birth only, and the birth matrix flips no site outside `B`
(the assigned pending records act inside `B`: (G4) with Lemma SUP). -/
structure BirthSep : Prop where
  cell_inj : ∀ τ τ' : TIx L bs, sCell R' bs τ = sCell R' bs τ' → τ = τ'
  asgA : ∀ (τ τ' : TIx L bs) (j : Z.st.aIdx), AsgAtom Z (tB τ) j → AsgAtom Z (tB τ') j → τ = τ'
  asgQ : ∀ (τ τ' : TIx L bs) (q : Z.st.pend.idx),
    AsgPend P Z (tC τ) q → AsgPend P Z (tC τ') q → τ = τ'
  flips : ∀ τ : TIx L bs, BHFibers.flips (birthOp P Z (tC τ) (tB τ)) ⊆ clip L (tB τ)

theorem sRot_supp {X : Finset (Fin L)} {C B : PP.Iv} (hB : clip L B ⊆ X)
    (hK : MFI.SupportedOn X (birthOp P Z C B)) : MFI.SupportedOn X (sRot P D Z C B).val := by
  unfold sRot
  apply controlled_supported hB
  intro e e' hee
  rw [slice_congr hK e e' hee]

theorem T_eq (c' : Fin (sPart L R').n) :
    (stepData P D Z R' bs).T c' =
      if h : ∃ τ : TIx L bs, sCell R' bs τ = c' then
        sRot P D Z (tC (Classical.choose h)) (tB (Classical.choose h))
      else 1 := rfl

theorem T_supp (h : BirthLoc P Z R' bs) (c' : Fin (sPart L R').n) :
    MFI.SupportedOn ((sPart L R').cell c') ((stepData P D Z R' bs).T c' : Op L) := by
  rw [T_eq]
  split_ifs with hex
  · have hc := Classical.choose_spec hex
    obtain ⟨h1, h2⟩ := h (Classical.choose hex)
    rw [hc] at h1 h2
    exact sRot_supp P D Z h1 h2
  · exact IntervalAverage.supportedOn_one _

theorem T_of_cell (hs : BirthSep P Z R' bs) (τ : TIx L bs) :
    (stepData P D Z R' bs).T (sCell R' bs τ) = sRot P D Z (tC τ) (tB τ) := by
  rw [T_eq]
  split_ifs with hex
  · have hτ : Classical.choose hex = τ := hs.cell_inj _ _ (Classical.choose_spec hex)
    rw [hτ]
  · exact absurd ⟨τ, rfl⟩ hex

theorem oldGates_supp' (hZ : FA Z.st) (s : StrongData Z.inter) (c' : Fin s.part.n) :
    MFI.SupportedOn (s.part.cell c') (s.oldGates c' : Op L) := by
  unfold StrongData.oldGates
  apply PX.list_prod_supported
  intro V hV
  obtain ⟨c, hc1, rfl⟩ := List.mem_map.1 hV
  have hcc' : Z.st.part.cell c ⊆ s.part.cell c' := of_decide_eq_true (List.mem_filter.1 hc1).2
  exact (hZ c).mono hcc'

/-- **(F-a) through a strong step**: local births keep every gate supported on its cell. -/
theorem FA_opStep (c : PP.StepCfg) (F : PP.Reg) (hZ : FA Z.st)
    (h : BirthLoc P Z (cc (commitBs c F bs)) bs) : FA (opStep P D c Z F bs).1.st := by
  intro c'
  show MFI.SupportedOn ((sPart L (cc (commitBs c F bs))).cell c')
    (((stepData P D Z (cc (commitBs c F bs)) bs).T c' : Op L) *
      ((stepData P D Z (cc (commitBs c F bs)) bs).oldGates c' : Op L))
  exact IntervalAverage.SupportedOn.mul' (T_supp P D Z _ bs h c')
    (oldGates_supp' Z hZ (stepData P D Z (cc (commitBs c F bs)) bs).toStrongData c')

theorem asgA_iff (hs : BirthSep P Z R' bs) (τ : (stepData P D Z R' bs).tIdx) (j : Z.st.aIdx) :
    (stepData P D Z R' bs).asgA j = some τ ↔ AsgAtom Z (tB τ) j := by
  show (if h : ∃ τ' : TIx L bs, AsgAtom Z (tB τ') j then some (Classical.choose h) else none) =
    some τ ↔ _
  constructor
  · intro h
    split_ifs at h with hex
    · have h1 := Classical.choose_spec hex
      have h' : Classical.choose hex = τ := Option.some.inj h
      subst h'
      exact h1
  · intro h
    split_ifs with hex
    · exact congrArg some (hs.asgA _ _ j (Classical.choose_spec hex) h)
    · exact absurd ⟨τ, h⟩ hex

theorem asgQ_iff (hs : BirthSep P Z R' bs) (τ : (stepData P D Z R' bs).tIdx) (q : Z.st.pend.idx) :
    (stepData P D Z R' bs).asgQ q = some τ ↔ AsgPend P Z (tC τ) q := by
  show (if h : ∃ τ' : TIx L bs, AsgPend P Z (tC τ') q then some (Classical.choose h) else none) =
    some τ ↔ _
  constructor
  · intro h
    split_ifs at h with hex
    · have h1 := Classical.choose_spec hex
      have h' : Classical.choose hex = τ := Option.some.inj h
      subst h'
      exact h1
  · intro h
    split_ifs with hex
    · exact congrArg some (hs.asgQ _ _ q (Classical.choose_spec hex) h)
    · exact absurd ⟨τ, h⟩ hex

/-- Under separation the table sum of a birth is its birth matrix. -/
theorem Atab_of {I : Inter L} (s : StrongData I) (τ : s.tIdx) (p : I.st.aIdx → Prop)
    (r : I.st.pend.idx → Prop) (hp : ∀ j, s.asgA j = some τ ↔ p j)
    (hr : ∀ q, s.asgQ q = some τ ↔ r q) :
    s.Atab τ = (∑ j ∈ univ.filter p, (I.st.atom j).op) +
      ∑' q, if r q then (I.st.pend.entry q).op else 0 := by
  unfold StrongData.Atab
  congr 1
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp j
  · refine tsum_congr fun q => ?_
    by_cases h : r q
    · rw [ite_eq_left h, ite_eq_left ((hr q).2 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hr q).1 h'))]

theorem Atab_eq (hs : BirthSep P Z R' bs) (τ : (stepData P D Z R' bs).tIdx) :
    (stepData P D Z R' bs).Atab τ = birthOp P Z (tC τ) (tB τ) := by
  rw [Atab_of _ τ (fun j => AsgAtom Z (tB τ) j) (fun q => AsgPend P Z (tC τ) q)
    (asgA_iff P D Z R' bs hs τ) (asgQ_iff P D Z R' bs hs τ)]
  rfl

/-- The birth matrix is Hermitian when the atoms and pending records are (W12 for `𝔚`). -/
theorem birthOp_herm (hH : I1WHerm.HermSt Z.st) (C B : PP.Iv) : (birthOp P Z C B).IsHermitian := by
  show (birthOp P Z C B)ᴴ = birthOp P Z C B
  rw [← Matrix.star_eq_conjTranspose]
  unfold birthOp
  rw [star_add, star_sum, tsum_star]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => hH.atom j
  · refine tsum_congr fun q => ?_
    split_ifs
    · exact hH.pend q
    · exact star_zero _

/-- **(F-c) for a new table**: under (BL) and (BS) the table `T K_B T^*` is diagonal. -/
theorem Ftab_isDiag (hH : I1WHerm.HermSt Z.st) (hl : BirthLoc P Z R' bs) (hs : BirthSep P Z R' bs)
    (τ : (stepData P D Z R' bs).tIdx) : ((stepData P D Z R' bs).Ftab τ).IsDiag := by
  have hK := Atab_eq P D Z R' bs hs τ
  have hX : MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ)) ((stepData P D Z R' bs).Atab τ) := by
    rw [hK]
    exact (hl τ).2
  have key := rsG_conj_gates ((sPart L R').cell (sCell R' bs τ)) ((sPart L R').cell_nonempty _)
    ((stepData P D Z R' bs).T (sCell R' bs τ)) ((stepData P D Z R' bs).Atab τ) hX
    (T_supp P D Z R' bs hl _) ((sPart L R').parts (stepData P D Z R' bs).T)
    (Partition.parts_supported _ _ (T_supp P D Z R' bs hl)) (Partition.parts_pairwise _ _) (by
      intro x hx
      obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
      by_cases hc : c' = sCell R' bs τ
      · subst hc
        exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ((sPart L R').cell_disjoint hc))
  have e1 : (stepData P D Z R' bs).Ftab τ =
      (BHComponents.gates ((sPart L R').parts (stepData P D Z R' bs).T) : Op L) *
        (stepData P D Z R' bs).Atab τ *
        star (BHComponents.gates ((sPart L R').parts (stepData P D Z R' bs).T) : Op L) := rfl
  rw [e1, key, ite_eq_left ⟨_, List.mem_ofFn.2 ⟨sCell R' bs τ, rfl⟩, rfl⟩,
    T_of_cell P D Z R' bs hs τ, hK]
  exact controlled_diag D (clip L (tB τ)) _ (birthOp_herm P Z hH _ _) (hs.flips τ)

/-- **(F-c) through a strong step**: under (BL) and (BS) every atom and table stays diagonal. -/
theorem FC_opStep (c : PP.StepCfg) (F : PP.Reg) (hZ : FC Z.st) (hH : I1WHerm.HermSt Z.st)
    (hl : BirthLoc P Z (cc (commitBs c F bs)) bs) (hs : BirthSep P Z (cc (commitBs c F bs)) bs) :
    FC (opStep P D c Z F bs).1.st := by
  intro j
  rcases j with j | τ
  · exact hZ j.1
  · exact Ftab_isDiag P D Z _ bs hH hl hs τ

theorem iv_sub_refl (I : PP.Iv) : I.Sub I := ⟨le_rfl, le_rfl⟩

theorem iv_sub_trans {I J K : PP.Iv} (h1 : I.Sub J) (h2 : J.Sub K) : I.Sub K :=
  ⟨le_trans h2.1 h1.1, le_trans h1.2 h2.2⟩

/-- Every core of a register and every committed `B` lies in a core after the commits. -/
theorem cores_commitBs_cover (c : PP.StepCfg) :
    ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (R : PP.Reg),
      (∀ Pc ∈ R.cores, ∃ Pc' ∈ (commitBs c R bs).cores, Pc.iv.Sub Pc'.iv) ∧
        (∀ q ∈ bs, ∃ Pc' ∈ (commitBs c R bs).cores, q.2.1.Sub Pc'.iv) := by
  intro bs
  induction bs with
  | nil =>
    intro R
    exact ⟨fun Pc hPc => ⟨Pc, hPc, iv_sub_refl _⟩, fun q hq => absurd hq List.not_mem_nil⟩
  | cons q bs ih =>
    intro R
    have e : commitBs c R (q :: bs) = commitBs c (R.commitOne c q.1 q.2.1 q.2.2) bs := rfl
    rw [e]
    obtain ⟨h1, h2⟩ := ih (R.commitOne c q.1 q.2.1 q.2.2)
    have hq : ∃ Pc' ∈ (commitBs c (R.commitOne c q.1 q.2.1 q.2.2) bs).cores, q.2.1.Sub Pc'.iv :=
      h1 ⟨q.2.1, c.a, q.2.2⟩ (by simp [PP.Reg.commitOne])
    refine ⟨fun Pc hPc => ?_, fun q' hq' => ?_⟩
    · by_cases hs : Pc.iv.Sub q.2.1
      · obtain ⟨Pc', h', hsub⟩ := hq
        exact ⟨Pc', h', iv_sub_trans hs hsub⟩
      · exact h1 Pc (by simp [PP.Reg.commitOne, hPc, hs])
    · rcases List.mem_cons.1 hq' with rfl | hq'
      · exact hq
      · exact h2 q' hq'

/-- **(F-b), free sites, through a strong step** (no hypothesis): every gate after the step commutes
with `Z_i` at every site in no core of the register after the step. -/
theorem FBf_opStep (c : PP.StepCfg) (F : PP.Reg) (hZ : FBf Z.st F) :
    FBf (opStep P D c Z F bs).1.st (cc (commitBs c F bs)) := by
  intro c' i hi
  have hcov := cores_commitBs_cover c bs F
  have hold : ∀ Pc ∈ F.cores, i ∉ clip L Pc.iv := by
    intro Pc hPc hiP
    obtain ⟨Pc', h', hsub⟩ := hcov.1 Pc hPc
    exact hi Pc' h' (clip_mono hsub hiP)
  have hnew : ∀ q ∈ bs, i ∉ clip L q.2.1 := by
    intro q hq hiq
    obtain ⟨Pc', h', hsub⟩ := hcov.2 q hq
    exact hi Pc' h' (clip_mono hsub hiq)
  show Commute (((stepData P D Z (cc (commitBs c F bs)) bs).T c' : Op L) *
      ((stepData P D Z (cc (commitBs c F bs)) bs).oldGates c' : Op L)) (I1FTens.Zs i)
  refine Commute.mul_left ?_ ?_
  · rw [T_eq P D Z (cc (commitBs c F bs)) bs c']
    split_ifs with hex
    · unfold sRot
      refine (controlled_commute_diag (S := {i}) ?_ _ _ (Zs_isDiag i) (I1FTens.loc_Zs i)).symm.symm
      rw [Finset.disjoint_singleton_left]
      exact hnew _ (List.get_mem _ _)
    · exact Commute.one_left _
  · unfold StrongData.oldGates
    rw [coe_list_prod]
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c0, -, rfl⟩ := List.mem_map.1 hu
    exact hZ c0 i hold

end Step

end I1VFrame
