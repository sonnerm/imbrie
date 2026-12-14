import imbrie.QUGCfStep
import imbrie.QUSvZone
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QUO2aRun

/-! # QRS5Zinv · S7: the zone invariant along a PROVIDER run (`QUSv.ZInv` along `wRunR`)

Round of 2026-12-09, item S5/S7, prefix `QRS5`. Log: `imbrie/QR_S5_log.md`.

QUSv proved that the strong step of the RULE run maps `ZInv Z` (after the pass) to `ZInv (zoneStep V bs)`
(`QUSv.zinv_step_box`), and `QUSv.zinv_run` carries it along a completed run `FC.wRunC`. The S5 runs are
provider runs (`QUO2aRun.wRunR`): any rotations with the supports `RotSupp`, tables written canonically
(`canonTab`) or as `T A T*` by mode. Here:

* `join_supported` (a block-diagonal operator `join Q f` over `Q ⊆ S` whose blocks depend only on the
  labels of `S` is supported on `S`; QURS's `controlled_supported` without unitarity), `canonTab_supp`;
* `gates_conj_suppZ`, `gates_conj_suppIn` (conjugation by the gates of ANY strong datum with the gate
  dichotomy), **`zinv_stepT`** (the provider step keeps the zone invariant: `ZInv Z` with `V ⊆ Z`,
  `GuardSepZ` at `V`, new cells = guards, `RotSupp` at `V` ⟹ `ZInv (zoneStep V bs)` of the output, for
  ANY table modes);
* **`zinv_runR`**: the zone invariant at every clock of ANY provider run (any history, sample, mask,
  providers, table modes), from the start, the pass hypothesis (`ZInv (K k) ⟹ ZInv (Km k)` after the
  pass, generic in the state: QUSv's `ZPassC`), `GuardSepZ` and `RotSupp` at `Km k`, and the new cells
  being the guards. This supplies the zone clauses `z`, `z'`, `zq`, `zq'`, `zF`, `zF'` of `ZoneInTR`. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QRS5

open BHFibers

variable {L : ℕ}

/-! ## 1. Supports of block-diagonal operators -/

/-- **A block-diagonal operator over `Q ⊆ S` whose blocks depend only on the labels of `S` is supported
on `S`** (`PX.RS.controlled_supported` without unitarity, same proof). -/
theorem join_supported {S Q : Finset (Fin L)} (hQS : Q ⊆ S) (f : Outside Q → Block Q)
    (hV : ∀ e e' : Outside Q, (∀ i : {i : Fin L // i ∉ Q}, i.val ∈ S → e i = e' i) → f e = f e') :
    MFI.SupportedOn S (join Q f) := by
  intro j hjS P
  have hjQ : j ∉ Q := fun h => hjS (hQS h)
  have hl1 : ∀ (s : Config L) (b : Fin 2),
      (labels Q (Function.update s j b)).1 = (labels Q s).1 := by
    intro s b; funext k
    have : k.val ≠ j := fun h => hjQ (h ▸ k.property)
    simp [labels, Equiv.piEquivPiSubtypeProd, Function.update_of_ne this]
  have hl2 : ∀ (s : Config L) (b : Fin 2), (labels Q (Function.update s j b)).2 =
      Function.update (labels Q s).2 ⟨j, hjQ⟩ b := by
    intro s b; funext k
    by_cases hk : k = ⟨j, hjQ⟩
    · subst hk; simp [labels, Equiv.piEquivPiSubtypeProd]
    · have : k.val ≠ j := fun h => hk (Subtype.ext h)
      simp [labels, Equiv.piEquivPiSubtypeProd, Function.update_of_ne this,
        Function.update_of_ne hk]
  have hj : ∀ s : Config L, (labels Q s).2 ⟨j, hjQ⟩ = s j := fun s => rfl
  show siteOp j P * join Q f = join Q f * siteOp j P
  ext s t
  rw [MFI.siteOp_mul_apply, MFI.mul_siteOp_apply]
  show ∑ b, P (s j) b * join Q f (Function.update s j b) t =
    ∑ b, join Q f s (Function.update t j b) * P b (t j)
  simp only [entry, hl1, hl2]
  by_cases hag : ∀ k : {i : Fin L // i ∉ Q}, k ≠ ⟨j, hjQ⟩ → (labels Q s).2 k = (labels Q t).2 k
  · have hVe : f (labels Q s).2 = f (labels Q t).2 := by
      apply hV
      intro i hiS
      have hij : i ≠ ⟨j, hjQ⟩ := fun h => hjS (by simpa [h] using hiS)
      exact hag i hij
    rw [Finset.sum_eq_single (t j), Finset.sum_eq_single (s j)]
    · have h1 : Function.update (labels Q s).2 ⟨j, hjQ⟩ (t j) = (labels Q t).2 := by
        funext k
        by_cases hk : k = ⟨j, hjQ⟩
        · subst hk; simp [hj]
        · simp [Function.update_of_ne hk, hag k hk]
      have h2 : (labels Q s).2 = Function.update (labels Q t).2 ⟨j, hjQ⟩ (s j) := by
        funext k
        by_cases hk : k = ⟨j, hjQ⟩
        · subst hk; simp [hj]
        · simp [Function.update_of_ne hk, hag k hk]
      rw [ite_eq_left h1, ite_eq_left h2, h1, hVe]
      ring
    · intro b _ hb
      have : ¬ (labels Q s).2 = Function.update (labels Q t).2 ⟨j, hjQ⟩ b := by
        intro h
        have := congrFun h ⟨j, hjQ⟩
        simp [hj] at this
        exact hb this.symm
      rw [ite_eq_right this]; simp
    · simp
    · intro b _ hb
      have : ¬ Function.update (labels Q s).2 ⟨j, hjQ⟩ b = (labels Q t).2 := by
        intro h
        have := congrFun h ⟨j, hjQ⟩
        simp [hj] at this
        exact hb this
      rw [ite_eq_right this]; simp
    · simp
  · have a1 : ∀ b, ¬ Function.update (labels Q s).2 ⟨j, hjQ⟩ b = (labels Q t).2 := by
      intro b h
      apply hag
      intro k hk
      have := congrFun h k
      simpa [Function.update_of_ne hk] using this
    have a2 : ∀ b, ¬ (labels Q s).2 = Function.update (labels Q t).2 ⟨j, hjQ⟩ b := by
      intro b h
      apply hag
      intro k hk
      have := congrFun h k
      simpa [Function.update_of_ne hk] using this
    simp [a1, a2]

/-- **The canonical table of `A` on `Q ⊆ S` is supported on `S` when `A` is.** -/
theorem canonTab_supp {S Q : Finset (Fin L)} (hQS : Q ⊆ S) {A : Op L} (hA : MFI.SupportedOn S A) :
    MFI.SupportedOn S (QUO2aRun.canonTab Q A) := by
  unfold QUO2aRun.canonTab
  refine join_supported hQS _ fun e e' hee => ?_
  rw [PX.RS.slice_congr hA e e' hee]

/-! ## 2. Conjugation by the gates of any strong datum -/

section Gates
variable {I : PX.Inter L} (s : StrongData I)

/-- **The gate dichotomy of a strong datum relative to a zone `Z'`** (QUSv's `GateDich` for any datum). -/
def GateDichS (Z' : Finset (Fin L)) : Prop :=
  ∀ c' : Fin s.part.n,
    (MFI.SupportedOn (s.part.cell c') (s.T c' : Op L) ∧ s.part.cell c' ⊆ Z') ∨
    MFI.SupportedOn Z'ᶜ (s.T c' : Op L)

theorem gates_conj_suppZ {Z' : Finset (Fin L)} (hG : GateDichS s Z') (K : Finset (Fin s.part.n))
    {F : Op L} (hF : MFI.SupportedOn (s.part.phys K ∪ Z'ᶜ) F) :
    MFI.SupportedOn (s.part.phys K ∪ Z'ᶜ) ((s.Tall : Op L) * F * star (s.Tall : Op L)) := by
  unfold StrongData.Tall
  refine QUSv.conj_gates_suppF _ hF _ fun x hx => ?_
  obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
  rcases hG c' with ⟨hT, hZ⟩ | hT
  · refine ⟨_, hT, ?_⟩
    by_cases hc : c' ∈ K
    · exact Or.inl ((s.part.cell_subset_phys hc).trans Finset.subset_union_left)
    · refine Or.inr (Finset.disjoint_union_right.2 ⟨I1MPass.disj_cell_phys _ hc, ?_⟩)
      exact Finset.disjoint_left.2 fun y hy hy' => (Finset.mem_compl.1 hy') (hZ hy)
  · exact ⟨_, hT, Or.inl Finset.subset_union_right⟩

theorem gates_conj_suppIn {Z' : Finset (Fin L)} (hG : GateDichS s Z') (K : Finset (Fin s.part.n))
    (hK : s.part.phys K ⊆ Z') {F : Op L} (hF : MFI.SupportedOn (s.part.phys K) F) :
    MFI.SupportedOn (s.part.phys K) ((s.Tall : Op L) * F * star (s.Tall : Op L)) := by
  unfold StrongData.Tall
  refine QUSv.conj_gates_suppF _ hF _ fun x hx => ?_
  obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
  rcases hG c' with ⟨hT, -⟩ | hT
  · refine ⟨_, hT, ?_⟩
    by_cases hc : c' ∈ K
    · exact Or.inl (s.part.cell_subset_phys hc)
    · exact Or.inr (I1MPass.disj_cell_phys _ hc)
  · exact ⟨_, hT, Or.inr (Finset.disjoint_left.2 fun y hy hy' => (Finset.mem_compl.1 hy) (hK hy'))⟩

end Gates

/-! ## 3. The provider step keeps the zone invariant -/

section Step
open I1OpStep QUO2aRun QUGCfStep
variable (P : PX.Params) (D : Diag L) (Zs : GState L) (R' : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))

/-- The new table atom of a provider output, by mode. -/
theorem outR_atom_inr {Z : GState L} (g : PW.GData Z) (cn : g.tIdx → Bool) (τ : g.tIdx) :
    (outR g cn).st.atom (.inr τ) = cond (cn τ)
      ⟨canonTab (g.tCore τ) (g.Atab τ), .table (g.tCore τ) (g.rho τ), {g.tCell τ}⟩
      (g.toStrongData.out.atom (.inr τ)) := rfl

/-- Its booking is its new cell, whatever the mode. -/
theorem outR_atom_inr_book {Z : GState L} (g : PW.GData Z) (cn : g.tIdx → Bool) (τ : g.tIdx) :
    ((outR g cn).st.atom (.inr τ)).book = {g.tCell τ} := by
  rw [outR_atom_inr]
  cases cn τ
  · rfl
  · rfl

theorem outT_book (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cm : (stepDataT P Zs R' bs t).tIdx → Bool) (τ : (stepDataT P Zs R' bs t).tIdx) :
    ((outR (stepDataT P Zs R' bs t) cm).st.atom (.inr τ)).book = {sCell R' bs τ} :=
  outR_atom_inr_book _ _ _

theorem outT_op (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cm : (stepDataT P Zs R' bs t).tIdx → Bool) (τ : (stepDataT P Zs R' bs t).tIdx) :
    ((outR (stepDataT P Zs R' bs t) cm).st.atom (.inr τ)).op =
      cond (cm τ) (canonTab (clip L (tB τ)) ((stepDataT P Zs R' bs t).Atab τ))
        ((stepDataT P Zs R' bs t).Ftab τ) := by
  rw [outR_atom_inr]
  cases cm τ
  · rfl
  · rfl

/-- The sums `A_τ` of the provider datum are the rule datum's (they do not see the rotations). -/
theorem atab_T (t : Fin bs.length → unitaryGroup (Config L) ℂ) (τ : TIx L bs) :
    (stepDataT P Zs R' bs t).Atab τ = (stepData P D Zs R' bs).Atab τ := rfl

/-- **The gate dichotomy of a provider step** at the zone after the step, from `RotSupp` at `V` and the new
cells being the guards. -/
theorem gateDichT {V : Finset (Fin L)} (rot : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ)
    (hs : RotSupp rot bs V)
    (sep : ∀ τ τ' : TIx L bs, τ ≠ τ' →
      Disjoint (clip L (I1VCompose.tS τ)) (clip L (I1VCompose.tS τ')))
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ)) :
    GateDichS (stepDataT P Zs R' bs (fun i => rot (bs.get i))).toStrongData (QUSv.zoneStep V bs) := by
  intro c'
  by_cases hex : ∃ τ : TIx L bs, sCell R' bs τ = c'
  · have e : (stepDataT P Zs R' bs (fun i => rot (bs.get i))).T c' =
        rot (bs.get (Classical.choose hex).1) := by
      simp only [stepDataT, stepStrongT, hex, ↓reduceDIte]
    rw [e]
    set τ := Classical.choose hex with hτ
    have hc' : sCell R' bs τ = c' := Classical.choose_spec hex
    have hm : bs.get τ.1 ∈ bs := List.get_mem _ _
    by_cases hV : clip L (I1VCompose.tS τ) ⊆ V
    · left
      show MFI.SupportedOn ((sPart L R').cell c') _ ∧ (sPart L R').cell c' ⊆ _
      rw [← hc', hcell τ]
      exact ⟨hs.near _ hm τ.2 hV, QUSv.guard_sub_zoneStep sep τ hV⟩
    · right
      have hout : clip L (I1VCompose.tS τ) ∪ Vᶜ ⊆ (QUSv.zoneStep V bs)ᶜ :=
        Finset.union_subset (QUSv.guard_sub_compl_zoneStep τ hV)
          (Finset.compl_subset_compl.2 (QUSv.zoneStep_sub V bs))
      exact (hs.out _ hm τ.2).mono hout
  · have e : (stepDataT P Zs R' bs (fun i => rot (bs.get i))).T c' = 1 := by
      simp only [stepDataT, stepStrongT, hex, ↓reduceDIte]
    rw [e]
    right
    exact IntervalAverage.supportedOn_one _

/-- The provider step datum with the rotations `rot` of the births. -/
abbrev gR (rot : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ) : PW.GData Zs :=
  stepDataT P Zs R' bs (fun i => rot (bs.get i))

/-- A new table atom of the provider output is supported where both of its possible operators are. -/
theorem outT_supp (rot : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ)
    (cm : (gR P Zs R' bs rot).tIdx → Bool) (τ : (gR P Zs R' bs rot).tIdx) {S : Finset (Fin L)}
    (hF : MFI.SupportedOn S ((gR P Zs R' bs rot).Ftab τ))
    (hC : MFI.SupportedOn S (canonTab (clip L (tB τ)) ((stepData P D Zs R' bs).Atab τ))) :
    MFI.SupportedOn S ((outR (gR P Zs R' bs rot) cm).st.atom (.inr τ)).op := by
  rw [outT_op]
  cases cm τ
  · exact hF
  · exact hC

/-- **The provider step keeps the zone invariant** (any rotations with `RotSupp` at `V`, ANY table modes
`cm`): from `ZInv Z` of the intermediate state with `V ⊆ Z`, the booking clauses `GuardSepZ` at `V` and the
new cells being the guards, the output satisfies `ZInv (zoneStep V bs)`. A canonical table `canonTab` of
a birth is supported where its sum `A_τ` is (`canonTab_supp`). -/
theorem zinv_stepT (D : Diag L) {Z V : Finset (Fin L)} (h : QUSv.ZInv Z Zs.st) (hVZ : V ⊆ Z)
    (gs : QUSv.GuardSepZ P Zs bs V)
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ))
    (rot : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ) (hs : RotSupp rot bs V)
    (cm : (gR P Zs R' bs rot).tIdx → Bool) :
    QUSv.ZInv (QUSv.zoneStep V bs) (outR (gR P Zs R' bs rot) cm).st := by
  have hZ : QUSv.zoneStep V bs ⊆ Z := (QUSv.zoneStep_sub V bs).trans hVZ
  have hc : Zᶜ ⊆ (QUSv.zoneStep V bs)ᶜ := Finset.compl_subset_compl.2 hZ
  have hG : GateDichS (gR P Zs R' bs rot).toStrongData (QUSv.zoneStep V bs) := gateDichT P Zs R' bs rot hs gs.sep hcell
  have hA := QUSv.atabDich_of P D Zs R' bs h hVZ gs hcell
  have hsub : ∀ K : Finset (Fin Zs.st.part.n),
      Zs.st.part.phys K ⊆ (sPart L R').phys (Zs.st.part.rebook (sPart L R') K) :=
    fun K => Zs.st.part.phys_subset_rebook _ K
  have hTab : ∀ τ : TIx L bs,
      MFI.SupportedOn ((sPart L R').phys {sCell R' bs τ} ∪ (QUSv.zoneStep V bs)ᶜ)
        ((gR P Zs R' bs rot).Atab τ) := by
    intro τ
    rw [Partition.phys_singleton, atab_T P D Zs R' bs]
    rcases hA τ with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1.mono Finset.subset_union_left
    · exact h1.mono Finset.subset_union_right
  have hcore : ∀ τ : TIx L bs, clip L (tB τ) ⊆ (sPart L R').cell (sCell R' bs τ) := by
    intro τ
    rw [hcell τ]
    exact clip_mono (gs.BS _ (List.get_mem _ _))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | q)
    · exact gates_conj_suppZ (gR P Zs R' bs rot).toStrongData hG _
        ((h.ord i).mono (Finset.union_subset_union (hsub _) hc))
    · exact gates_conj_suppZ (gR P Zs R' bs rot).toStrongData hG _
        ((h.pend q.1).mono (Finset.union_subset_union (hsub _) hc))
  · rintro (i | q) hi
    · exact gates_conj_suppIn (gR P Zs R' bs rot).toStrongData hG _ hi
        ((h.ordIn i ((hsub _).trans (hi.trans hZ))).mono (hsub _))
    · exact gates_conj_suppIn (gR P Zs R' bs rot).toStrongData hG _ hi
        ((h.pendIn q.1 ((hsub _).trans (hi.trans hZ))).mono (hsub _))
  · intro q
    exact gates_conj_suppZ (gR P Zs R' bs rot).toStrongData hG _
      ((h.pend q.1).mono (Finset.union_subset_union (hsub _) hc))
  · intro q hq
    exact gates_conj_suppIn (gR P Zs R' bs rot).toStrongData hG _ hq
      ((h.pendIn q.1 ((hsub _).trans (hq.trans hZ))).mono (hsub _))
  · rintro (j | τ)
    · exact (h.atom j.1).mono (Finset.union_subset_union (hsub _) hc)
    · have hb := outT_book P Zs R' bs (fun i => rot (bs.get i)) cm τ
      have hsupp : MFI.SupportedOn ((sPart L R').phys {sCell R' bs τ} ∪ (QUSv.zoneStep V bs)ᶜ)
          ((outR (gR P Zs R' bs rot) cm).st.atom (.inr τ)).op := by
        refine outT_supp P D Zs R' bs rot cm τ ?_ ?_
        · exact gates_conj_suppZ (gR P Zs R' bs rot).toStrongData hG {sCell R' bs τ} (hTab τ)
        · refine canonTab_supp ?_ (hTab τ)
          rw [Partition.phys_singleton]
          exact (hcore τ).trans Finset.subset_union_left
      exact QLPass.supp_mono hsupp (Finset.union_subset_union
        (congrArg (outR (gR P Zs R' bs rot) cm).st.part.phys hb).symm.le subset_rfl)
  · rintro (j | τ) hj
    · exact (h.atomIn j.1 ((hsub _).trans (hj.trans hZ))).mono (hsub _)
    · have hb := outT_book P Zs R' bs (fun i => rot (bs.get i)) cm τ
      have hle : (sPart L R').phys {sCell R' bs τ} ⊆
          (outR (gR P Zs R' bs rot) cm).st.part.phys ((outR (gR P Zs R' bs rot) cm).st.atom (.inr τ)).book :=
        (congrArg (outR (gR P Zs R' bs rot) cm).st.part.phys hb).symm.le
      have hj0 : (sPart L R').phys {sCell R' bs τ} ⊆ QUSv.zoneStep V bs := hle.trans hj
      have hj' : (sPart L R').cell (sCell R' bs τ) ⊆ QUSv.zoneStep V bs := by
        rw [← Partition.phys_singleton]; exact hj0
      refine QLPass.supp_mono (S := (sPart L R').phys {sCell R' bs τ}) ?_ hle
      rcases hA τ with ⟨h1, -⟩ | ⟨-, h2⟩
      · refine outT_supp P D Zs R' bs rot cm τ ?_ ?_
        · refine gates_conj_suppIn (gR P Zs R' bs rot).toStrongData hG {sCell R' bs τ} hj0 ?_
          show MFI.SupportedOn ((sPart L R').phys {sCell R' bs τ}) ((stepData P D Zs R' bs).Atab τ)
          rw [Partition.phys_singleton]
          exact h1
        · rw [Partition.phys_singleton]
          exact canonTab_supp (hcore τ) h1
      · exact absurd hj' h2

end Step

/-! ## 4. Along a provider run -/

section Run
open I1OpStep I1OpRun QUO2aRun QUGCfStep
variable (par : I1FRun.Params) (W : I1WRun.WPar) (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ)
  (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **S7 for provider runs: the zone invariant at every clock of ANY provider run** (any history, sample,
mask, provider, table modes; zones `K k` before the pass, `Km k` after it), from the start, the pass
hypothesis in the form "`ZInv (K k)` before ⟹ `ZInv (Km k)` after" (QUSv's `ZPassC`; the pass `wPassC`
is the same function for provider runs and completed runs), the booking clauses `GuardSepZ` at `Km k`,
the supports `RotSupp` of the provider at `Km k`, the new cells being the guards, and the next zone inside
the zone after the step. `D` is any rule (only the sums `A_τ`, which do not see it, are read). -/
theorem zinv_runR (D : Diag L) (K Km : ℕ → Finset (Fin L)) (N : ℕ)
    (h0 : QUSv.ZInv (K 0) (wRunR par W R cn ω o Y0 F0 H 0).Y.st)
    (hpass : ∀ k < N, QUSv.ZInv (K k) (wRunR par W R cn ω o Y0 F0 H k).Y.st →
      QUSv.ZInv (Km k) (FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H k)).st)
    (hgs : ∀ k < N, QUSv.GuardSepZ W.P (FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H k)) (birthsAt H k)
      (Km k))
    (hrot : ∀ k < N, RotSupp (fun c => R k c (FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H k)))
      (birthsAt H k) (Km k))
    (hcell : ∀ k < N, ∀ τ : TIx L (birthsAt H k),
      (sPart L (wRunR par W R cn ω o Y0 F0 H (k + 1)).F).cell
        (sCell (wRunR par W R cn ω o Y0 F0 H (k + 1)).F (birthsAt H k) τ) = clip L (I1VCompose.tS τ))
    (hnext : ∀ k < N, K (k + 1) ⊆ QUSv.zoneStep (Km k) (birthsAt H k)) :
    (∀ k ≤ N, QUSv.ZInv (K k) (wRunR par W R cn ω o Y0 F0 H k).Y.st) ∧
      (∀ k < N, QUSv.ZInv (Km k) (FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H k)).st) := by
  have hrun : ∀ k ≤ N, QUSv.ZInv (K k) (wRunR par W R cn ω o Y0 F0 H k).Y.st := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have hZ := hpass k (by omega) (ih (by omega))
      have hs := zinv_stepT W.P (FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H k))
        (wRunR par W R cn ω o Y0 F0 H (k + 1)).F (birthsAt H k) D hZ subset_rfl (hgs k (by omega))
        (hcell k (by omega)) (fun c => R k c (FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H k)))
        (hrot k (by omega)) (fun τ => cn k ((birthsAt H k).get τ.1))
      exact hs.anti (hnext k (by omega))
  exact ⟨hrun, fun k hk => hpass k hk (hrun k hk.le)⟩

end Run

end QRS5
