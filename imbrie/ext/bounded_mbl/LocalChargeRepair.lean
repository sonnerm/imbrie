import imbrie.ext.bounded_mbl.Islands
import imbrie.ext.bounded_mbl.MeasurableCoreBasis
import imbrie.ext.bounded_mbl.RepairedFrameEnergy

/-! # Charge-preserving local gates for physically separated hopping islands -/

open MBL MBL.Imbrie Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Classical

noncomputable section
namespace BoundedMBL.LocalChargeRepair
open RepairedBlockSpectrum (fields centered anchorValue charge)

variable {L : ℕ}

/-- A frame or Hamiltonian has no entries between distinct values of `q`. -/
def Preserves {κ : Type*} (q : Config L → κ) (A : Op L) : Prop :=
  ∀ s t, q s ≠ q t → A s t = 0

private theorem Preserves.mul {κ : Type*} {q : Config L → κ} {A B : Op L}
    (hA : Preserves q A) (hB : Preserves q B) : Preserves q (A*B) := by
  intro s t ne
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro u _
  by_cases same : q s = q u
  · rw [hB _ _ (fun e => ne (same.trans e)),mul_zero]
  · rw [hA _ _ same,zero_mul]

/-- The same local function of the core operator handles all frozen spectator
labels and preserves the designated window charge, even at degeneracies. -/
theorem measurable_controlled_charge_diagonalizer (F W : Finset (Fin L)) :
    let X := {A : Op L // ControlledOn F W A ∧ A.IsHermitian ∧ Preserves (blockCharge W) A}
    ∃ f : X → unitaryGroup (Config L) ℂ, Measurable f ∧ ∀ A,
      ControlledOn F W (f A).val ∧ (inEigenbasis (f A) A.val).IsDiag ∧ Preserves (blockCharge W) (f A).val := by
  intro X
  let G := unitaryGroup (Config L) ℂ
  have compact : IsCompact (G : Set (Op L)) :=
    (isCompact_closedBall (0 : Op L) 1).of_isClosed_subset isClosed_unitary (by
      intro Y hY
      simpa [Metric.mem_closedBall] using (CStarRing.norm_coe_unitary (⟨Y,hY⟩ : unitary (Op L))).le)
  let : CompactSpace G := isCompact_iff_compactSpace.mp compact
  let gate (p : X × G) : Op L := p.2.val
  have ug : Continuous gate := continuous_subtype_val.comp continuous_snd
  have dc : Continuous (fun p : X × G => inEigenbasis p.2 p.1.val) :=
    (ug.mul (continuous_subtype_val.comp continuous_fst)).mul ug.star
  apply compact_selector (R := {p : X × G | ControlledOn F W (gate p) ∧
    (inEigenbasis p.2 p.1.val).IsDiag ∧ Preserves (blockCharge W) (gate p)})
  · have fl : IsClosed {p : X × G | FlipsIn F (gate p)} := by
      simp only [FlipsIn,Set.ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_eq (ug.matrix_elem s t) continuous_const
    have sp : IsClosed {p : X × G | MFI.SupportedOn W (gate p)} := by
      simp only [MFI.SupportedOn,Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun P =>
        isClosed_eq (continuous_const.mul ug) (ug.mul continuous_const)
    have di : IsClosed {p : X × G | (inEigenbasis p.2 p.1.val).IsDiag} := by
      simp only [Matrix.IsDiag,Pairwise,Set.ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_eq (dc.matrix_elem s t) continuous_const
    have ch : IsClosed {p : X × G | Preserves (blockCharge W) (gate p)} := by
      simp only [Preserves,Set.ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_eq (ug.matrix_elem s t) continuous_const
    have eq : {p : X × G | ControlledOn F W (gate p)} =
        {p | FlipsIn F (gate p)} ∩ {p | MFI.SupportedOn W (gate p)} := by
      ext p; exact ⟨fun h => ⟨h.flips,h.support⟩,fun h => ⟨h.1,h.2⟩⟩
    exact (eq ▸ fl.inter sp).inter (di.inter ch)
  · intro A
    let q (s : {j // j ∈ W} → Fin 2) : ℝ := ∑ i, (Anderson.zsign (s i)).re
    have eq (s : Config L) : q (fun i => s i) = blockCharge W s := by
      simpa [q,blockCharge] using W.sum_attach (fun i => (Anderson.zsign (s i)).re)
    obtain ⟨u,ctrl,di,ch⟩ := exists_controlled_sector_diagonalizer q A.property.1 A.property.2.1 (by
      intro s t ne
      apply A.property.2.2 s t
      rwa [eq,eq] at ne)
    exact ⟨u,ctrl,di,fun s t ne => ch s t (by rw [eq,eq]; exact ne)⟩

/-- The cut condition used by `island_block_data`. Inter-block Ising terms
read frozen spins on both sides of each cut. -/
abbrev FrozenCuts (active : Finset (Fin L)) (c : Composition L) : Prop :=
  ∀ j (h : j+1 < L), c.index ⟨j,by omega⟩ ≠ c.index ⟨j+1,h⟩ ↔ islandCut active j

private theorem term_charge (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) (ω : Disorder) (o : ℕ) (b : Fin c.length) :
    Preserves (blockCharge (HeavyTail.blockSites c b)) (islandBlockTerm active J Δ ω o c b) := by
  intro s t ne
  have st : s ≠ t := fun e => ne (congrArg _ e)
  rw [islandBlockTerm,Matrix.add_apply,boxHam_zero_diagonal,WeakLink.blockOp_diagonal,diagonal_apply_ne _ st,
    zero_add,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro k hk
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hk
  by_cases hp : k.val+1 < L
  · let j : Fin L := ⟨k.val+1,hp⟩
    have hn : k ≠ j := fun e => by have := congrArg Fin.val e; dsimp [j] at this; omega
    have same : c.index k = c.index j := by
      by_contra no
      have := ((hc k.val hp).mp no) k ha hp
      omega
    have hk' : k ∈ HeavyTail.blockSites c b := by simp [HeavyTail.blockSites,hb]
    have hj' : j ∈ HeavyTail.blockSites c b := by simp [HeavyTail.blockSites,← same,hb]
    have eq := congrFun (congrFun (chargePinch_hop (HeavyTail.blockSites c b) k j hn) s) t
    have hzero : hop k j s t = 0 := by simpa [chargePinch,ne,hk',hj'] using eq.symm
    simp [cutBond,hp,j,zz,hzero]
  · simp [cutBond,hp]

/-- Choose the first site of each composition block as the field anchor. -/
def anchor (c : Composition L) (b : Fin c.length) : Fin L := c.embedding b ⟨0,c.blocks_pos' b.val b.isLt⟩

private theorem anchor_index (c : Composition L) (b : Fin c.length) : c.index (anchor c b)=b :=
  c.index_embedding b _

private theorem measured_fields (c : Composition L) : Measurable (fields ∘ centered c.index (anchor c)) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j < L
  · simp only [Function.comp_apply,fields, h, ↓reduceDIte,centered]
    fun_prop
  · simp only [Function.comp_apply,fields, h, ↓reduceDIte]
    exact measurable_const

private theorem measurable_term (active : Finset (Fin L)) (c : Composition L) (J Δ : ℝ) (b : Fin c.length) :
    Measurable (fun ω : Disorder => islandBlockTerm active J Δ ω 0 c b) := by
  apply Measurable.of_eval_matrix
  intro s t
  simp only [islandBlockTerm,Matrix.add_apply]
  apply Measurable.add _ measurable_const
  change Measurable (fun ω => ∏ a, Function.update (fun t => (1 : Op (c.blocksFun t))) b (boxHam 0 Δ ω _ _) a
    (WeakLink.blockRes c a s) (WeakLink.blockRes c a t))
  apply Finset.measurable_prod
  intro a _
  by_cases e : a=b
  · subst a
    simp only [Function.update_self]
    exact measurable_sweep_entry (fun _ => id) (fun _ => 0) 0 Δ _ 0 _ _
  · simp only [Function.update_of_ne e]
    exact measurable_const

/-- One gated island, selected using only centered fields on its own block. -/
def gate (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) (x : Fin L → ℝ) (b : Fin c.length) : unitaryGroup (Config L) ℂ :=
  let ω := fields (centered c.index (anchor c) x)
  let hd := island_block_data active J Δ ω 0 c hc
  (measurable_controlled_charge_diagonalizer (mobileSites active) (HeavyTail.blockSites c b)).choose
    ⟨islandBlockTerm active J Δ ω 0 c b,hd.2.1 b,hd.2.2.1 b,term_charge active c hc J Δ ω 0 b⟩

private theorem gate_center_spec (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) (x : Fin L → ℝ) (b : Fin c.length) :
    let ω := fields (centered c.index (anchor c) x)
    let U := gate active c hc J Δ x b
    ControlledOn (mobileSites active) (HeavyTail.blockSites c b) (U : Op L) ∧
      (inEigenbasis U (islandBlockTerm active J Δ ω 0 c b)).IsDiag ∧
      Preserves (blockCharge (HeavyTail.blockSites c b)) (U : Op L) := by
  intro ω U
  exact (measurable_controlled_charge_diagonalizer _ _).choose_spec.2 _

/-- These gates are Borel functions of the physical finite-volume fields. -/
theorem gate_measurable (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) (b : Fin c.length) : Measurable (fun x => gate active c hc J Δ x b) :=
  (measurable_controlled_charge_diagonalizer _ _).choose_spec.1.comp
    ((measurable_term active c J Δ b).comp (measured_fields c)).subtype_mk

private theorem centered_shift (c : Composition L) (x : Fin L → ℝ) (h : Fin c.length → ℝ) :
    centered c.index (anchor c) (x + fun j => h (c.index j)) = centered c.index (anchor c) x := by
  funext j
  simp [centered,anchor_index c (c.index j)]

/-- Every gate ignores shifts constant on each island, independently of
frozen spectator labels. -/
theorem gate_shift (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) (x : Fin L → ℝ) (h : Fin c.length → ℝ) (b : Fin c.length) :
    gate active c hc J Δ (x + fun j => h (c.index j)) b = gate active c hc J Δ x b := by
  unfold gate
  simp only [centered_shift]

private theorem block_box_congr (Δ : ℝ) (c : Composition L) (b : Fin c.length) (ω ν : Disorder)
    (eq : ∀ j : Fin (c.blocksFun b), ω (c.sizeUpTo b+j.val) = ν (c.sizeUpTo b+j.val)) :
    boxHam 0 Δ ω (c.sizeUpTo b) (c.blocksFun b) = boxHam 0 Δ ν (c.sizeUpTo b) (c.blocksFun b) := by
  unfold boxHam chainHam
  exact Finset.sum_congr rfl (fun j _ => by dsimp only; rw [eq j])

private theorem field_embedding (c : Composition L) (b : Fin c.length) (x : Fin L → ℝ)
    (j : Fin (c.blocksFun b)) : fields x (c.sizeUpTo b+j.val) = x (c.embedding b j) := by
  have hh : c.sizeUpTo b+j.val < L := by
    rw [← c.coe_embedding b j]
    exact (c.embedding b j).isLt
  simp only [fields,hh,↓reduceDIte]
  exact congrArg x (Fin.ext (c.coe_embedding b j).symm)

private theorem centered_field (c : Composition L) (b : Fin c.length) (x : Fin L → ℝ) (j : Fin (c.blocksFun b)) :
    fields (centered c.index (anchor c) x) (c.sizeUpTo b+j.val) = x (c.embedding b j)-x (anchor c b) := by
  rw [field_embedding]
  simp only [centered,c.index_embedding]

/-- The gate only reads relative fields within its own block. This allows
arbitrary changes outside its block and a constant offset inside it. -/
theorem gate_local_shift (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) (x y : Fin L → ℝ) (b : Fin c.length) (h : ℝ)
    (eq : ∀ j ∈ HeavyTail.blockSites c b, x j = y j+h) :
    gate active c hc J Δ x b = gate active c hc J Δ y b := by
  unfold gate
  apply congrArg (measurable_controlled_charge_diagonalizer _ _).choose
  apply Subtype.ext
  change islandBlockTerm active J Δ (fields (centered c.index (anchor c) x)) 0 c b =
    islandBlockTerm active J Δ (fields (centered c.index (anchor c) y)) 0 c b
  simp only [islandBlockTerm,Nat.zero_add]
  rw [block_box_congr Δ c b _ (fields (centered c.index (anchor c) y))]
  intro j
  rw [centered_field,centered_field,eq (c.embedding b j) (by simp [HeavyTail.blockSites,c.index_embedding]),
    eq (anchor c b) (by simp [HeavyTail.blockSites,anchor_index c b])]
  ring

private theorem block_charge_res (c : Composition L) (b : Fin c.length) (s : Config L) :
    blockCharge (Finset.univ : Finset (Fin (c.blocksFun b))) (WeakLink.blockRes c b s) =
      blockCharge (HeavyTail.blockSites c b) s := by
  have eq : Finset.univ.map (c.embedding b).toEmbedding = HeavyTail.blockSites c b := by
    ext i
    rw [Finset.mem_map]
    simp only [Finset.mem_univ,true_and,RelEmbedding.coe_toEmbedding,HeavyTail.blockSites,Finset.mem_filter]
    change (i ∈ Set.range (c.embedding b)) ↔ _
    exact (c.mem_range_embedding_iff' (j := i) (i := b)).trans eq_comm
  rw [← eq,blockCharge,blockCharge,Finset.sum_map]
  rfl

private theorem term_recover (active : Finset (Fin L)) (c : Composition L) (J Δ : ℝ)
    (x : Fin L → ℝ) (b : Fin c.length) :
    let y := centered c.index (anchor c) x
    islandBlockTerm active J Δ (fields x) 0 c b = islandBlockTerm active J Δ (fields y) 0 c b +
      diagonal (fun s => ((x (anchor c b)*blockCharge (HeavyTail.blockSites c b) s : ℝ):ℂ)) := by
  intro y
  let I : Finset (Fin (c.blocksFun b)) := Finset.univ
  let h := x (anchor c b)
  let φ := shiftFields (regionFields (c.sizeUpTo b) I) h (fields y)
  have eq := block_box_congr Δ c b (fields x) φ (fun j => by
    dsimp [φ]
    rw [shiftFields,ite_eq_left ((mem_regionFields _ _ j).mpr (Finset.mem_univ _))]
    rw [field_embedding]
    change x (c.embedding b j) = fields (centered c.index (anchor c) x) (c.sizeUpTo b+j.val)+h
    rw [centered_field]
    dsimp [h]
    ring)
  simp only [islandBlockTerm,Nat.zero_add]
  rw [eq,show φ=shiftFields (regionFields (c.sizeUpTo b) I) h (fields y) from rfl,
    boxHam_shiftFields,WeakLink.blockOp_add,WeakLink.blockOp_diagonal]
  simp only [I,block_charge_res,h]
  abel

private theorem preserves_commutes {κ : Type*} {q : Config L → κ} {A : Op L}
    (p : Preserves q A) (f : κ → ℂ) : Commute A (diagonal fun s => f (q s)) := by
  ext s t
  rw [mul_diagonal,diagonal_mul]
  by_cases h : q s = q t
  · rw [h,mul_comm]
  · rw [p s t h,zero_mul,mul_zero]

/-- Each local gate diagonalizes its actual island term, preserves its charge,
and leaves every frozen spectator spin unchanged. -/
theorem gate_spec (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) (x : Fin L → ℝ) (b : Fin c.length) :
    let U := gate active c hc J Δ x b
    ControlledOn (mobileSites active) (HeavyTail.blockSites c b) (U : Op L) ∧
      (inEigenbasis U (islandBlockTerm active J Δ (fields x) 0 c b)).IsDiag ∧
      Preserves (blockCharge (HeavyTail.blockSites c b)) (U : Op L) := by
  intro U
  obtain ⟨ctrl,di,ch⟩ := gate_center_spec active c hc J Δ x b
  refine ⟨ctrl,?_,ch⟩
  rw [term_recover]
  have cm := preserves_commutes ch (fun a => ((x (anchor c b)*a : ℝ):ℂ))
  unfold inEigenbasis at di ⊢
  rw [mul_add,add_mul,cm.eq,Matrix.mul_assoc (diagonal _),
    show (U:Op L)*star (U:Op L)=1 from Unitary.coe_mul_star_self U,mul_one]
  exact di.add (Matrix.isDiag_diagonal _)

/-- The simultaneous supported frame. -/
def frame (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) (x : Fin L → ℝ) : unitaryGroup (Config L) ℂ :=
  ((List.finRange c.length).map (gate active c hc J Δ x)).prod

theorem frame_measurable (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) : Measurable (frame active c hc J Δ) := by
  have aux (l : List (Fin c.length)) : Measurable fun x => (l.map (gate active c hc J Δ x)).prod := by
    induction l with
    | nil => exact measurable_const
    | cons a l ih => exact (gate_measurable active c hc J Δ a).mul ih
  exact aux _

theorem frame_entries (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) (s t : Config L) : Measurable (fun x => (frame active c hc J Δ x : Op L) s t) :=
  (measurable_subtype_coe.comp (frame_measurable active c hc J Δ)).eval_matrix

theorem frame_shift (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) (x : Fin L → ℝ) (h : Fin c.length → ℝ) :
    frame active c hc J Δ (x + fun j => h (c.index j)) = frame active c hc J Δ x := by
  unfold frame
  rw [funext (gate_shift active c hc J Δ x h)]

private theorem preserves_other (c : Composition L) (b d : Fin c.length) (ne : d ≠ b)
    {A : Op L} (supp : MFI.SupportedOn (HeavyTail.blockSites c b) A) :
    Preserves (blockCharge (HeavyTail.blockSites c d)) A := by
  intro s t diff
  by_contra! nz
  apply diff
  apply Finset.sum_congr rfl
  intro j hj
  have hout : j ∉ HeavyTail.blockSites c b := fun hk => ne
    ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hk).2)
  by_cases eq : s j=t j
  · rw [eq]
  · exact (nz (HeavyTail.apply_eq_zero_of_commute_z A j (supp j hout (pauli 2)).symm s t eq)).elim

theorem frame_charge (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) (x : Fin L → ℝ) : Preserves (charge c.index) (frame active c hc J Δ x : Op L) := by
  have g (b : Fin c.length) : Preserves (charge c.index) (gate active c hc J Δ x b : Op L) := by
    intro s t diff
    obtain ⟨d,ne⟩ := Function.ne_iff.mp diff
    change blockCharge (HeavyTail.blockSites c d) s ≠ blockCharge (HeavyTail.blockSites c d) t at ne
    obtain ⟨ctrl,_,ch⟩ := gate_spec active c hc J Δ x b
    by_cases h : d=b
    · subst d
      exact ch s t ne
    · exact preserves_other c b d h ctrl.support s t ne
  have build (l : List (Fin c.length)) :
      Preserves (charge c.index) ((l.map (gate active c hc J Δ x)).prod : Op L) := by
    induction l with
    | nil =>
      intro s t ne
      apply Matrix.one_apply_ne
      exact fun e => ne (congrArg _ e)
    | cons a l ih => exact (g a).mul ih
  exact build _

/-- Exact supported diagonalization of the physical partial Hamiltonian,
including the crossing Ising terms. The frame preserves every block charge. -/
theorem frame_spec (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) (x : Fin L → ℝ) :
    let U := frame active c hc J Δ x
    (inEigenbasis U (partialHam J Δ (fields x) 0 active)).IsDiag ∧
      (∀ Z, BlockClosed c Z → ∀ A, MFI.SupportedOn Z A → MFI.SupportedOn Z (inEigenbasis U A)) ∧
      FlipsIn (mobileSites active) (U : Op L) ∧ Preserves (charge c.index) (U : Op L) := by
  intro U
  obtain ⟨eq,ctrl,_,di,fixed⟩ := island_block_data active J Δ (fields x) 0 c hc
  rw [eq]
  obtain ⟨hd,hs,hf⟩ := rotate_block_product c _ _ _ ctrl di fixed (gate active c hc J Δ x)
    (fun b => (gate_spec active c hc J Δ x b).1) (fun b => (gate_spec active c hc J Δ x b).2.1)
  exact ⟨hd,hs,hf,frame_charge active c hc J Δ x⟩

/-- Physical energy labels in the supported frame. -/
def energy (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) (x : Fin L → ℝ) (s : Config L) : ℝ :=
  RepairedBlockSpectrum.partialFrameEnergy active J Δ (frame active c hc J Δ) x s

theorem energy_measurable (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) (s : Config L) : Measurable (fun x => energy active c hc J Δ x s) :=
  RepairedBlockSpectrum.measurable_partialFrameEnergy active J Δ (frame active c hc J Δ)
    (frame_entries active c hc J Δ) s

theorem energy_exact (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) (x : Fin L → ℝ) :
    inEigenbasis (frame active c hc J Δ x) (partialHam J Δ (fields x) 0 active) =
      diagonal (fun s => (energy active c hc J Δ x s : ℂ)) := by
  let A := inEigenbasis (frame active c hc J Δ x) (partialHam J Δ (fields x) 0 active)
  have herm : A.IsHermitian := MBL.LightCone.isHermitian_inEigenbasis (partialHam_isHermitian ..)
  calc
    A = diagonal A.diag := (frame_spec active c hc J Δ x).1.diagonal_diag.symm
    _ = _ := by
      congr 1
      funext s
      exact (show ((A s s).re:ℂ) = A s s from herm.coe_re_apply_self s).symm

/-- Relative fields determine the supported basis; rigid block shifts add
exactly the corresponding charge term to the repaired physical energy. -/
theorem energy_shift (active : Finset (Fin L)) (c : Composition L) (hc : FrozenCuts active c)
    (J Δ : ℝ) (x : Fin L → ℝ) (h : Fin c.length → ℝ) (s : Config L) :
    energy active c hc J Δ (x + fun j => h (c.index j)) s =
      energy active c hc J Δ x s + ∑ b, h b * charge c.index s b := by
  exact RepairedBlockSpectrum.partial_frame_energy_shift c.index active J Δ (frame active c hc J Δ)
    (frame_shift active c hc J Δ) (frame_charge active c hc J Δ) x h s

end BoundedMBL.LocalChargeRepair
