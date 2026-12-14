import imbrie.PMBasic
import imbrie.PKOutputs

/-! # PM: finite-stage outputs and the limit lemma

`StageOutputs Kw μ H δ` is the `Outputs` shape at a finite stage: the same weak part (with the
same deterministic interval weak locality for `Ad(U*)` and `Ad(U)`), gates on pairwise disjoint
nonempty intervals covering the volume, but exactness replaced by the quantitative
diagonalization error `‖offDiag(V H V*)‖ ≤ δ` (operator norm, `V = gates parts * U`).

`exists_limit`: a sequence of stages with `δ_k → 0` (at fixed `L` and `H`) yields an exact
`Outputs Kw μ H` whose support list is the stage support list for infinitely many `k`; if the weak
parts converge, the limit weak part is their limit. The proof: the support lists range over a
finite set (pairwise disjoint nonempty subsets of `Fin L`), so one of them recurs infinitely
often; along those stages `(U_k, gates_k)` lies in the compact set
`unitary × Π_C (unitary ∩ supported on C)`; a convergent subsequence has an exact limit (the
off-diagonal norm is continuous) and the weak bounds are closed conditions.

No hypothesis on the partitions across stages is needed for exactness. Consequences:

* `limit_radius_le`: a radius bound that holds at all stages from some point on (e.g. a
  finite-stage component theorem) holds for the limit.
* `limit_radius_le_iff`: if the partitions only coarsen in `k`, the limit radius is the supremum
  of the stage radii: `R_i ≤ m ↔ ∀ k, R_i^{(k)} ≤ m`.

The limit lemma ensures that finite-stage estimates are not lost when passing from the approximate
to the exact target. -/

noncomputable section
open MBL MBL.Imbrie Matrix Filter Topology
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.PMLimit
open PKOutputs BHComponents PMBasic

variable {L : ℕ}

/-- The off-diagonal part of a matrix. -/
def offDiag (A : Op L) : Op L := A - diagonal fun s => A s s

theorem isDiag_of_offDiag_eq_zero {A : Op L} (h : offDiag A = 0) : A.IsDiag := by
  intro s t hst
  have := congrFun (congrFun h s) t
  simpa [offDiag, diagonal_apply_ne _ hst] using this

/-- The `Outputs` shape at a finite stage, with diagonalization error at most `δ`. -/
structure StageOutputs (Kw μ : ℝ) (H : Op L) (δ : ℝ) where
  two_le_Kw : 2 ≤ Kw
  μ_pos : 0 < μ
  U : unitaryGroup (Config L) ℂ
  parts : List (Component L)
  supported : Supported parts
  interval : ∀ x ∈ parts, IsInterval x.1
  pairwise : parts.Pairwise fun x y => Disjoint x.1 y.1
  cover : ∀ i : Fin L, ∃ x ∈ parts, i ∈ x.1
  nonempty : ∀ x ∈ parts, x.1.Nonempty
  error : opNorm (offDiag (inEigenbasis (gates parts * U) H)) ≤ δ
  weak_fwd : ∀ I : Finset (Fin L), IsInterval I → ∀ O : Op L, MFI.SupportedOn I O → ∀ s : ℕ,
    opNorm (star (U : Op L) * O * (U : Op L) - localize (thicken I s) (star (U : Op L) * O * (U : Op L))) ≤
      Kw * I.card * opNorm O * Real.exp (-μ * s)
  weak_inv : ∀ I : Finset (Fin L), IsInterval I → ∀ O : Op L, MFI.SupportedOn I O → ∀ s : ℕ,
    opNorm ((U : Op L) * O * star (U : Op L) - localize (thicken I s) ((U : Op L) * O * star (U : Op L))) ≤
      Kw * I.card * opNorm O * Real.exp (-μ * s)

/-! ### Topology -/

theorem continuous_localize (S : Finset (Fin L)) : Continuous (localize S : Op L → Op L) := by
  refine continuous_matrix fun s t => ?_
  simp only [localize, of_apply]
  split_ifs
  · exact continuous_const.mul (continuous_finsetSum _ fun w _ =>
      (continuous_apply _).comp ((continuous_apply _).comp continuous_id))
  · exact continuous_const

theorem continuous_offDiag : Continuous (offDiag : Op L → Op L) :=
  continuous_id.sub (Continuous.matrix_diagonal (continuous_pi fun s =>
    (continuous_apply s).comp ((continuous_apply s).comp continuous_id)))

theorem continuous_opNorm : Continuous (opNorm : Op L → ℝ) := by
  have : (opNorm : Op L → ℝ) = fun A => ‖A‖ := funext MFI.opNorm_eq
  rw [this]; exact continuous_norm

theorem isCompact_unitary : IsCompact (unitary (Op L) : Set (Op L)) := by
  have hK : IsCompact ((Set.pi Set.univ fun _ : Config L =>
      Set.pi Set.univ fun _ : Config L => Metric.closedBall (0 : ℂ) 1) : Set (Op L)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hK.of_isClosed_subset (isClosed_unitary (R := Op L)) fun U hU => ?_
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  intro i j
  exact entry_norm_bound_of_unitary hU i j

theorem isClosed_supportedOn (S : Finset (Fin L)) :
    IsClosed {A : Op L | MFI.SupportedOn S A} := by
  have : {A : Op L | MFI.SupportedOn S A} = ⋂ j : Fin L, ⋂ (_ : j ∉ S),
      ⋂ P : Matrix (Fin 2) (Fin 2) ℂ, {A | siteOp j P * A = A * siteOp j P} := by
    ext A; simp [MFI.SupportedOn, Commute, SemiconjBy]
  rw [this]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun P =>
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

theorem continuous_ofFn_prod : ∀ n : ℕ, Continuous fun g : Fin n → Op L => (List.ofFn g).prod
  | 0 => by simpa using continuous_const
  | n + 1 => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact (continuous_apply 0).mul ((continuous_ofFn_prod n).comp
      (continuous_pi fun j => continuous_apply j.succ))

theorem coe_gates (xs : List (Component L)) :
    ((gates xs : unitaryGroup (Config L) ℂ) : Op L) = (xs.map fun x => (x.2 : Op L)).prod := by
  induction xs with
  | nil => simp [gates]
  | cons x xs ih =>
    simp only [gates, List.map_cons, List.prod_cons, Submonoid.coe_mul] at ih ⊢
    rw [ih]

/-! ### The number of support lists is finite -/

theorem length_le_card_union : ∀ (xs : List (Finset (Fin L))),
    xs.Pairwise Disjoint → (∀ S ∈ xs, S.Nonempty) → xs.length ≤ (xs.foldr (· ∪ ·) ∅).card
  | [], _, _ => by simp
  | S :: xs, hp, hne => by
    rw [List.pairwise_cons] at hp
    have ih := length_le_card_union xs hp.2 fun T hT => hne T (by simp [hT])
    have hd : Disjoint S (xs.foldr (· ∪ ·) ∅) := by
      have : ∀ ys : List (Finset (Fin L)), (∀ T ∈ ys, Disjoint S T) →
          Disjoint S (ys.foldr (· ∪ ·) ∅) := by
        intro ys h
        induction ys with
        | nil => simp
        | cons T ys ih' =>
          simp only [List.foldr_cons]
          exact Finset.disjoint_union_right.2 ⟨h T (by simp), ih' fun U hU => h U (by simp [hU])⟩
      exact this xs hp.1
    have h1 : 1 ≤ S.card := Finset.card_pos.2 (hne S (by simp))
    simp only [List.length_cons, List.foldr_cons, Finset.card_union_of_disjoint hd]
    omega

theorem length_le (xs : List (Component L)) (hp : xs.Pairwise fun x y => Disjoint x.1 y.1)
    (hne : ∀ x ∈ xs, x.1.Nonempty) : (xs.map Prod.fst).length ≤ L := by
  have h := length_le_card_union (xs.map Prod.fst) (List.pairwise_map.2 hp)
    (fun S hS => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hS; exact hne x hx)
  exact h.trans ((Finset.card_le_univ _).trans (by simp))

/-- Some support list recurs infinitely often along any sequence of stages. -/
theorem frequently_supports {Kw μ : ℝ} {H : Op L} {δ : ℕ → ℝ}
    (st : ∀ k, StageOutputs Kw μ H (δ k)) :
    ∃ cs : List (Finset (Fin L)), ∃ᶠ k in atTop, (st k).parts.map Prod.fst = cs := by
  set T := {l : List (Finset (Fin L)) | l.length ≤ L}
  have hT : T.Finite := List.finite_length_le _ _
  by_contra hno
  push Not at hno
  have hall : ∀ᶠ k in atTop, ∀ cs ∈ T, (st k).parts.map Prod.fst ≠ cs :=
    (hT.eventually_all).2 fun cs _ => by
      simpa [Filter.not_frequently] using hno cs
  obtain ⟨k, hk⟩ := hall.exists
  exact hk _ (length_le _ (st k).pairwise (st k).nonempty) rfl

/-! ### The limit lemma -/

/-- Data of a stage with support list `cs` as a point of `Op L × (Fin cs.length → Op L)`. -/
def point {Kw μ : ℝ} {H : Op L} {δ : ℝ} (cs : List (Finset (Fin L))) (s : StageOutputs Kw μ H δ) :
    Op L × (Fin cs.length → Op L) :=
  ((s.U : Op L), fun j => (s.parts.map fun x => (x.2 : Op L)).getD j 1)

theorem gates_eq_point {Kw μ : ℝ} {H : Op L} {δ : ℝ} (cs : List (Finset (Fin L)))
    (s : StageOutputs Kw μ H δ) (hc : s.parts.map Prod.fst = cs) :
    ((gates s.parts : unitaryGroup (Config L) ℂ) : Op L) = (List.ofFn (point cs s).2).prod := by
  rw [coe_gates]
  congr 1
  have hlen : (s.parts.map fun x => (x.2 : Op L)).length = cs.length := by
    rw [← hc]; simp
  refine List.ext_getElem (by simp [hlen]) fun j h1 h2 => ?_
  simp only [List.getElem_ofFn, point]
  rw [List.getD_eq_getElem]

theorem point_mem {Kw μ : ℝ} {H : Op L} {δ : ℝ} (cs : List (Finset (Fin L)))
    (s : StageOutputs Kw μ H δ) (hc : s.parts.map Prod.fst = cs) :
    point cs s ∈ (unitary (Op L) : Set (Op L)) ×ˢ
      Set.pi Set.univ (fun j : Fin cs.length =>
        (unitary (Op L) : Set (Op L)) ∩ {A | MFI.SupportedOn cs[j] A}) := by
  refine ⟨s.U.2, fun j _ => ?_⟩
  have hlen : s.parts.length = cs.length := by rw [← hc]; simp
  have hj : (j : ℕ) < s.parts.length := by rw [hlen]; exact j.2
  have e : (point cs s).2 j = (s.parts[(j : ℕ)]'hj).2 := by
    simp only [point]
    rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  have hfst : (s.parts[(j : ℕ)]'hj).1 = cs[j] := by
    have := congrArg (fun l => l[(j : ℕ)]?) hc
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some] at this
    rw [List.getElem?_eq_getElem j.2] at this
    exact Option.some.inj this
  rw [e]
  refine ⟨(s.parts[(j : ℕ)]'hj).2.2, ?_⟩
  have := s.supported _ (List.getElem_mem hj)
  rw [hfst] at this
  exact this

/-- **The limit lemma.** Stages with `δ_k → 0` give exact outputs (same `Kw, μ`) whose support
list is a stage support list infinitely often; if the weak parts converge, the limit weak part is
their limit. -/
theorem exists_limit {Kw μ : ℝ} {H : Op L} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (st : ∀ k, StageOutputs Kw μ H (δ k)) :
    ∃ o : Outputs Kw μ H,
      (∃ᶠ k in atTop, o.parts.map Prod.fst = (st k).parts.map Prod.fst) ∧
      ∀ U₀ : Op L, Tendsto (fun k => ((st k).U : Op L)) atTop (𝓝 U₀) → (o.U : Op L) = U₀ := by
  obtain ⟨cs, hc⟩ := frequently_supports st
  obtain ⟨φ, hφ, hφc⟩ := Filter.extraction_of_frequently_atTop hc
  set K : Set (Op L × (Fin cs.length → Op L)) := (unitary (Op L) : Set (Op L)) ×ˢ
      Set.pi Set.univ (fun j : Fin cs.length =>
        (unitary (Op L) : Set (Op L)) ∩ {A | MFI.SupportedOn cs[j] A})
  have hK : IsCompact K := isCompact_unitary.prod (isCompact_univ_pi fun j =>
    isCompact_unitary.inter_right (isClosed_supportedOn _))
  obtain ⟨a, ha, ψ, hψ, lim⟩ := hK.tendsto_subseq (x := fun n => point cs (st (φ n)))
    fun n => point_mem cs _ (hφc n)
  have hU : a.1 ∈ unitary (Op L) := ha.1
  have hg : ∀ j : Fin cs.length, a.2 j ∈ unitary (Op L) ∧ MFI.SupportedOn cs[j] (a.2 j) :=
    fun j => ha.2 j (Set.mem_univ _)
  -- the limit parts
  let parts : List (Component L) := List.ofFn fun j : Fin cs.length => (cs[j], ⟨a.2 j, (hg j).1⟩)
  have hfst : parts.map Prod.fst = cs := by
    simp only [parts, List.map_ofFn, Function.comp_def]
    exact List.ofFn_getElem
  have hgates : ((gates parts : unitaryGroup (Config L) ℂ) : Op L) = (List.ofFn a.2).prod := by
    rw [coe_gates]
    simp [parts, List.map_ofFn, Function.comp_def]
  -- frequently equal support lists
  have hfreq : ∃ᶠ k in atTop, parts.map Prod.fst = (st k).parts.map Prod.fst := by
    rw [Filter.frequently_atTop]
    intro K
    exact ⟨φ K, hφ.id_le K, by rw [hfst, hφc K]⟩
  -- transfer of support-list properties
  have mem_parts : ∀ x ∈ parts, ∃ y ∈ (st (φ 0)).parts, y.1 = x.1 := by
    intro x hx
    have : x.1 ∈ (st (φ 0)).parts.map Prod.fst := by
      rw [hφc 0, ← hfst]; exact List.mem_map_of_mem hx
    obtain ⟨y, hy, e⟩ := List.mem_map.1 this
    exact ⟨y, hy, e⟩
  -- the frames along the subsequence
  set F : Op L × (Fin cs.length → Op L) → Op L := fun p => (List.ofFn p.2).prod * p.1
  have hF : Continuous F := ((continuous_ofFn_prod _).comp continuous_snd).mul continuous_fst
  have hFk : ∀ n, F (point cs (st (φ n))) = ((gates (st (φ n)).parts * (st (φ n)).U :
      unitaryGroup (Config L) ℂ) : Op L) := by
    intro n
    simp only [F, Submonoid.coe_mul, gates_eq_point cs _ (hφc n)]
    rfl
  -- exactness
  have exact : (inEigenbasis (gates parts * ⟨a.1, hU⟩) H).IsDiag := by
    apply isDiag_of_offDiag_eq_zero
    set G : Op L × (Fin cs.length → Op L) → ℝ := fun p => opNorm (offDiag (F p * H * star (F p)))
    have hG : Continuous G := continuous_opNorm.comp (continuous_offDiag.comp
      ((hF.mul continuous_const).mul (continuous_star.comp hF)))
    have t1 : Tendsto (fun n => G (point cs (st (φ (ψ n))))) atTop (𝓝 (G a)) :=
      (hG.tendsto a).comp lim
    have t2 : Tendsto (fun n => δ (φ (ψ n))) atTop (𝓝 0) :=
      hδ.comp ((hφ.comp hψ).tendsto_atTop)
    have le : G a ≤ 0 := le_of_tendsto_of_tendsto' t1 t2 fun n => by
      have := (st (φ (ψ n))).error
      simp only [G, hFk, inEigenbasis] at this ⊢
      exact this
    have e : F a = ((gates parts * ⟨a.1, hU⟩ : unitaryGroup (Config L) ℂ) : Op L) := by
      simp only [F, Submonoid.coe_mul, hgates]
    have z : G a = 0 := le_antisymm le (by simp only [G]; exact norm_nonneg _)
    simp only [G, e, MFI.opNorm_eq, norm_eq_zero] at z
    exact z
  -- the weak bounds pass to the limit
  have tU : Tendsto (fun n => ((st (φ (ψ n))).U : Op L)) atTop (𝓝 a.1) :=
    (continuous_fst.tendsto a).comp lim
  have weak_fwd : ∀ I : Finset (Fin L), IsInterval I → ∀ O : Op L, MFI.SupportedOn I O →
      ∀ s : ℕ, opNorm (star a.1 * O * a.1 - localize (thicken I s) (star a.1 * O * a.1)) ≤
        Kw * I.card * opNorm O * Real.exp (-μ * s) := by
    intro I hI O hO s
    have hc' : Continuous fun V : Op L =>
        opNorm (star V * O * V - localize (thicken I s) (star V * O * V)) := by
      have h1 : Continuous fun V : Op L => star V * O * V :=
        (continuous_star.mul continuous_const).mul continuous_id
      exact continuous_opNorm.comp (h1.sub ((continuous_localize _).comp h1))
    exact le_of_tendsto' ((hc'.tendsto _).comp tU) fun n => (st (φ (ψ n))).weak_fwd I hI O hO s
  have weak_inv : ∀ I : Finset (Fin L), IsInterval I → ∀ O : Op L, MFI.SupportedOn I O →
      ∀ s : ℕ, opNorm (a.1 * O * star a.1 - localize (thicken I s) (a.1 * O * star a.1)) ≤
        Kw * I.card * opNorm O * Real.exp (-μ * s) := by
    intro I hI O hO s
    have hc' : Continuous fun V : Op L =>
        opNorm (V * O * star V - localize (thicken I s) (V * O * star V)) := by
      have h1 : Continuous fun V : Op L => V * O * star V :=
        (continuous_id.mul continuous_const).mul continuous_star
      exact continuous_opNorm.comp (h1.sub ((continuous_localize _).comp h1))
    exact le_of_tendsto' ((hc'.tendsto _).comp tU) fun n => (st (φ (ψ n))).weak_inv I hI O hO s
  refine ⟨{ two_le_Kw := (st 0).two_le_Kw
            μ_pos := (st 0).μ_pos
            U := ⟨a.1, hU⟩
            parts := parts
            supported := ?_
            interval := ?_
            pairwise := ?_
            cover := ?_
            exact := exact
            weak_fwd := weak_fwd
            weak_inv := weak_inv }, hfreq, ?_⟩
  · intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact (hg j).2
  · intro x hx
    obtain ⟨y, hy, e⟩ := mem_parts x hx
    rw [← e]; exact (st (φ 0)).interval y hy
  · have := (st (φ 0)).pairwise
    rw [← List.pairwise_map (R := fun S T : Finset (Fin L) => Disjoint S T)] at this ⊢
    rw [hfst, ← hφc 0]
    exact this
  · intro i
    obtain ⟨y, hy, hi⟩ := (st (φ 0)).cover i
    have : y.1 ∈ parts.map Prod.fst := by
      rw [hfst, ← hφc 0]; exact List.mem_map_of_mem hy
    obtain ⟨x, hx, e⟩ := List.mem_map.1 this
    exact ⟨x, hx, e ▸ hi⟩
  · intro U₀ hU₀
    have t' : Tendsto (fun n => ((st (φ (ψ n))).U : Op L)) atTop (𝓝 U₀) :=
      hU₀.comp ((hφ.comp hψ).tendsto_atTop)
    exact tendsto_nhds_unique tU t'

/-! ### Radii of the limit -/

/-- Stage partitions coarsen: every part at stage `k` lies in a part at stage `k + 1`. -/
def Coarsening {Kw μ : ℝ} {H : Op L} {δ : ℕ → ℝ} (st : ∀ k, StageOutputs Kw μ H (δ k)) : Prop :=
  ∀ k, ∀ x ∈ (st k).parts, ∃ y ∈ (st (k + 1)).parts, x.1 ⊆ y.1

theorem Coarsening.refines {Kw μ : ℝ} {H : Op L} {δ : ℕ → ℝ}
    {st : ∀ k, StageOutputs Kw μ H (δ k)} (h : Coarsening st) {k k' : ℕ} (hk : k ≤ k') :
    ∀ x ∈ (st k).parts, ∃ y ∈ (st k').parts, x.1 ⊆ y.1 := by
  induction hk with
  | refl => exact fun x hx => ⟨x, hx, subset_rfl⟩
  | step _ ih =>
    intro x hx
    obtain ⟨y, hy, s1⟩ := ih x hx
    obtain ⟨z, hz, s2⟩ := h _ y hy
    exact ⟨z, hz, s1.trans s2⟩

/-- A radius bound valid at all late stages holds for the limit (e.g. a finite-stage component
theorem passes to the exact limit). -/
theorem limit_radius_le {Kw μ : ℝ} {H : Op L} {δ : ℕ → ℝ} {st : ∀ k, StageOutputs Kw μ H (δ k)}
    {o : Outputs Kw μ H} (ho : ∃ᶠ k in atTop, o.parts.map Prod.fst = (st k).parts.map Prod.fst)
    {i : Fin L} {m : ℕ} (h : ∀ᶠ k in atTop, radius (st k).parts i ≤ m) : o.radius i ≤ m := by
  obtain ⟨k, e, hk⟩ := (ho.and_eventually h).exists
  rw [Outputs.radius, radius_eq_of_fst e]; exact hk

/-- With coarsening partitions, the limit radius is the supremum of the stage radii. -/
theorem limit_radius_le_iff {Kw μ : ℝ} {H : Op L} {δ : ℕ → ℝ} {st : ∀ k, StageOutputs Kw μ H (δ k)}
    (hco : Coarsening st) {o : Outputs Kw μ H}
    (ho : ∃ᶠ k in atTop, o.parts.map Prod.fst = (st k).parts.map Prod.fst) (i : Fin L) (m : ℕ) :
    o.radius i ≤ m ↔ ∀ k, radius (st k).parts i ≤ m := by
  constructor
  · intro h k
    obtain ⟨k', hk'⟩ := (Filter.frequently_atTop.1 ho) k
    rw [Outputs.radius, radius_eq_of_fst hk'.2] at h
    exact (radius_mono_of_refines (hco.refines hk'.1) i).trans h
  · intro h
    exact limit_radius_le ho (Eventually.of_forall h)

end ImbrieModel.PMLimit
