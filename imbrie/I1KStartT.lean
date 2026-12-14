import imbrie.I1KStart
import imbrie.I1TCover
import imbrie.I1FRun
import imbrie.I1OpStart
import imbrie.I1UStart
import imbrie.I1KStartAux

/-!
# I1KStartT: T5's cover `CovT` at the prefix start (task K-2, the cover with booking supports)

Worker T6, round I1c; log `imbrie/I1K_log.md` §3. T5's `I1TCover.CovT` (atoms in a duplicate-free order
of the non-table atoms, images with the physical values, supports inside the sites of the bookings,
images equal only for equal bookings; cores exactly `coreList`; records; `U`) at the start
`I1OpStart.fstart` (any parameters, any number of prefix stages), and (X2) (`TabCoh`) there: the two
start inputs of `I1TRun.covT_wRun` (`hstart`, `hT0`) for `𝔚` from the prefix. This file imports T5's
`I1TCover` (built 04:12); a change of `CovD` there may require adapting it.

* `loc_sector`: a prefix sector is supported on the sites of its buffer `I^{±1} ∩ Λ` (its booking).
* `promote_listS`: promotions with chosen supports and tags (no core).
* **`covT_fstart`**, **`tabCoh_fstart`**, **`start_wRunP`** (`CovT` and `TabCoh` at clock `0` of `wRunP`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1KStartT

open MBL ImbrieModel PX PX.SB I1FRun I1OpStart I1UStart I1KStartAux I1KStart I1TCover
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## Supports -/

/-- **A prefix sector is supported on the sites of its buffer** `I^{±1} ∩ Λ` (its booking). -/
theorem loc_sector (x : Prefix.Regular L) : I1FTens.Loc (buf x.visit) x.value := by
  have hflip : ∀ j : Fin L, j ∉ buf (L := L) x.visit → x.flip j = 0 := by
    intro j hj
    apply x.inside j
    intro hm
    apply hj
    simp only [buf, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold Prefix.InBuffer
    unfold Birth.Geometry.Ival.Mem at hm
    omega
  apply I1FEmb.loc_of_entry
  · intro s t hst j hj
    by_contra hne
    apply hst
    show (if t = s + x.flip then ((x.row s : ℝ) : ℂ) else 0) = 0
    rw [ite_eq_right]
    intro ht
    apply hne
    rw [ht, Pi.add_apply, hflip j hj, add_zero]
  · intro s t j hj b b'
    have hrow : ∀ c : Fin 2, x.row (Function.update s j c) = x.row s := fun c =>
      x.reads _ _ fun i hi => by
        have hij : i ≠ j := fun h => hj (by
          rw [← h]
          simp only [buf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hi)
        exact Function.update_of_ne hij _ _
    have hcond : ∀ c : Fin 2, (Function.update t j c = Function.update s j c + x.flip) ↔
        (∀ k, k ≠ j → t k = s k + x.flip k) := by
      intro c
      constructor
      · intro h k hk
        have := congrFun h k
        simpa [Function.update_of_ne hk] using this
      · intro h
        funext k
        by_cases hk : k = j
        · subst hk
          simp [hflip k hj]
        · simp [Function.update_of_ne hk, h k hk]
    show (if Function.update t j b = Function.update s j b + x.flip then
        ((x.row (Function.update s j b) : ℝ) : ℂ) else 0) =
      (if Function.update t j b' = Function.update s j b' + x.flip then
        ((x.row (Function.update s j b') : ℝ) : ℂ) else 0)
    by_cases h : ∀ k, k ≠ j → t k = s k + x.flip k
    · rw [ite_eq_left ((hcond b).mpr h), ite_eq_left ((hcond b').mpr h), hrow, hrow]
    · rw [ite_eq_right (fun h' => h ((hcond b).mp h')),
        ite_eq_right (fun h' => h ((hcond b').mp h'))]

theorem cellOf_single (i : Fin L) : ((Partition.single L).cellOf i : Fin L) = i := by
  have h : i ∈ (Partition.single L).cell (show Fin (Partition.single L).n from i) := by
    rw [Partition.mem_cell]
    exact ⟨le_refl _, Nat.lt_succ_self _⟩
  exact (Partition.single L).cellOf_eq h

theorem phys_fstart' (P : PX.Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (L : ℕ)
    (plus : Config L) (X : Op L) : I1OpPhys.phys (fstart P n ω o L μ plus).st X = X :=
  I1UStart.phys_fstartD P _ plus X

/-! ## Promotion with chosen supports and tags, without core -/

theorem promote_listS {par : I1FRun.Params} {s : St L} (h : Run par s) (hc : cores s = []) :
    ∀ (l : List (Op L × Finset (Fin L) × ℕ)), (∀ x ∈ l, x.1 ∈ s.recs ∧ I1FTens.Loc x.2.1 x.1) →
      ∃ s', Run par s' ∧
        s'.ref = s.ref ++ (l.map fun x => (⟨Tmap par s x.1, x.2.1, false, x.2.2⟩ : I1FRun.Atom L)).map
          Item.atom ∧ s'.recs = s.recs ∧ s'.U = s.U := by
  intro l
  induction l generalizing s with
  | nil => exact fun _ => ⟨s, h, by simp, rfl, rfl⟩
  | cons x l ih =>
    intro hl
    have h1 := Run.promote h (hl x List.mem_cons_self).1 x.2.1 (hl x List.mem_cons_self).2
      (fun P hP => by rw [hc] at hP; exact absurd hP List.not_mem_nil) x.2.2
    have hc1 : cores { s with ref := s.ref ++ [.atom ⟨Tmap par s x.1, x.2.1, false, x.2.2⟩] } = [] := by
      rw [cores_append_atom, hc]
    obtain ⟨s', h', href, hrecs, hU⟩ := ih h1 hc1 (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    refine ⟨s', h', ?_, hrecs, hU⟩
    rw [href, I1VModel.Tmap_append_atom]
    simp

/-! ## T5's cover at the start -/

/-- **T5's cover `CovT` at the prefix start** (input `hstart` of `I1TRun.covT_wRun`), for ANY
parameters and number of prefix stages: the run of `I1KStart.coversX_fstart`, with the positive atoms
promoted on the sites of their bookings (`loc_sector`) and tagged by their index, the bare atoms of
`init` on their sites; atoms in the order bare (in `bareList` order), then positive; no core. -/
theorem covT_fstart (par : I1FRun.Params) (P : PX.Params) (n : Numerics) (μ : ℤ → Bool)
    (ω : Disorder) (o : ℤ) (L : ℕ) (plus : Config L) (F : PP.Reg) (hF : F.cores = [])
    (gt : PP.Iv → ℝ × ℝ) : CovT par (fstart P n ω o L μ plus) F gt := by
  intro I Q
  have hrun : RunPS par ω o (sdata P n μ ω o L).out := runPS_run par P.χ n (K P) μ P.γ ω o L (K P)
  have hprun : ∀ p ∈ (sdata P n μ ω o L).origs, FamPS par ω o p.fam :=
    prunPS par P.χ n (K P) μ P.γ ω o L (K P)
  have hord : FamPS par ω o (ordFamD (sdata P n μ ω o L)) :=
    famPS_add par (famPS_ofList par _ hrun.reg) hrun.tail
  have hpos : ∀ i : PosIdxD (sdata P n μ ω o L), ∃ y, PS par ω o y ∧
      posTermD (sdata P n μ ω o L) i = Prefix.diagonalPart y :=
    fun i => hrun.diag _ (List.get_mem _ _)
  choose yOf hyPS hyEq using hpos
  let lI : List (Op L) := I.toList.map fun i => ((ordFamD (sdata P n μ ω o L)).term i.1).value
  let lQ : List (Op L) := Q.toList.map fun q => (pendTermD (sdata P n μ ω o L) q).value
  let lP : List (Op L) :=
    (Finset.univ : Finset (PosIdxD (sdata P n μ ω o L))).toList.map fun i => (yOf i).value
  have hall : ∀ A ∈ lI ++ lQ ++ lP, I1VModel.Prod par (s0 ω o L) A := by
    intro A hA
    rcases List.mem_append.mp hA with hA | hA
    · rcases List.mem_append.mp hA with hA | hA
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hA
        exact hord i.1
      · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hA
        exact hprun _ (List.get_mem _ _) q.2.1
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hA
      exact hyPS i
  obtain ⟨s2, h2, he2, hmem2⟩ :=
    I1VModel.prod_list (lI ++ lQ ++ lP) hall (s0 ω o L) (run_s0 par ω o) (I1VModel.Ext.rfl' _)
  have hc2 : cores s2 = [] := by rw [he2.cores_eq, cores_s0]
  let tP : List (Op L × Finset (Fin L) × ℕ) :=
    (Finset.univ : Finset (PosIdxD (sdata P n μ ω o L))).toList.map
      fun i => ((yOf i).value, buf (yOf i).visit, i.1.val)
  obtain ⟨s3, h3, href3, hrecs3, hU3⟩ := promote_listS h2 hc2 tP (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨hmem2 _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩)), loc_sector (yOf i)⟩)
  have hU3' : s3.U = 1 := by rw [hU3, he2.U]; rfl
  obtain ⟨s4, h4, href4, hrecs4, hU4⟩ := rotU par P.χ n (K P) μ P.γ ω o L (K P) s3 h3 hU3'
  -- the images
  let imgA : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxD (sdata P n μ ω o L) → I1FRun.Atom L := fun j =>
    match j with
    | .inl b => ⟨bareVal (bareCS ω o b).1 (bareCS ω o b).2, (bareCS ω o b).2, true, 0⟩
    | .inr i => ⟨Tmap par s2 (yOf i).value, buf (yOf i).visit, false, i.1.val⟩
  let ordA : List ((Fin L ⊕ Fin (L + 1)) ⊕ PosIdxD (sdata P n μ ω o L)) :=
    (List.finRange (L + (L + 1))).map (fun m => Sum.inl (finSumFinEquiv.symm m)) ++
      (Finset.univ : Finset (PosIdxD (sdata P n μ ω o L))).toList.map Sum.inr
  have hatoms : atoms s4 = ordA.map imgA := by
    have e4 : atoms s4 = atoms s3 := by unfold atoms; rw [href4]
    rw [e4, atoms_of_ref href3, he2.atoms_eq, atoms_s0]
    show _ = List.map imgA (_ ++ _)
    rw [List.map_append]
    congr 1
    · unfold bareList
      rw [List.map_map, List.map_map]
      rfl
    · rw [List.map_map, List.map_map]
      rfl
  have hcores : cores s4 = [] := by
    have e4 : cores s4 = cores s3 := by unfold cores; rw [href4]
    rw [e4, cores_of_ref href3, hc2]
  have hT : ∀ i : PosIdxD (sdata P n μ ω o L), (imgA (.inr i)).val =
      (posTermD (sdata P n μ ω o L) i).value := by
    intro i
    show Tmap par s2 (yOf i).value = _
    rw [he2.Tmap_eq, Tmap_s0, I1KStartAux.pinch_univ_eq_diag, hyEq i, Prefix.pinch_value]
  have hrec : ∀ A ∈ lI ++ lQ ++ lP, A ∈ s4.recs := fun A hA =>
    hrecs4 (by rw [hrecs3]; exact hmem2 A hA)
  have hnodup : ordA.Nodup := by
    show List.Nodup (_ ++ _)
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange _).map fun a b h => ?_, (Finset.nodup_toList _).map
      Sum.inr_injective, ?_⟩
    · exact finSumFinEquiv.symm.injective (Sum.inl_injective h)
    · intro a ha b hb hab
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
      cases hab
  have hmemAll : ∀ j, j ∈ ordA := by
    intro j
    rcases j with b | i
    · refine List.mem_append_left _ (List.mem_map.mpr ⟨finSumFinEquiv b, List.mem_finRange _, ?_⟩)
      rw [Equiv.symm_apply_apply]
    · exact List.mem_append_right _ (List.mem_map.mpr
        ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩)
  refine ⟨s4, ordA, imgA, ⟨h4, hatoms, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hnodup
  · -- every atom, none a table
    intro j
    refine ⟨fun _ => ?_, fun _ => hmemAll j⟩
    rintro ⟨K, ρ, hK⟩
    rcases j with b | i <;> cases hK
  · -- values
    intro j _
    rw [phys_fstart']
    rcases j with b | i
    · exact bareTerm_eq ω o b
    · exact hT i
  · -- supports
    intro j _
    rcases j with b | i
    · show (bareCS ω o b).2 ⊆ (Partition.single L).phys ((Partition.single L).meeting (bareSites b))
      have hb : (bareCS ω o b).2 = bareSites b := by rcases b with i | k <;> rfl
      rw [hb]
      exact Partition.subset_phys_meeting _ _
    · intro k hk
      rw [Partition.mem_phys]
      show (Partition.single L).cellOf k ∈ buf (posTermD (sdata P n μ ω o L) i).visit
      have hk' : ((Partition.single L).cellOf k : Fin L) ∈ buf (yOf i).visit := by
        rw [cellOf_single]
        exact hk
      rw [hyEq i]
      exact hk'
  · -- injectivity on bookings
    intro j _ j' _ hjj
    rcases j with b | i <;> rcases j' with b' | i'
    · have hn : (bareCS ω o b).2 = (bareCS ω o b').2 := congrArg I1FRun.Atom.supp hjj
      have hb : ∀ c : Fin L ⊕ Fin (L + 1), (bareCS ω o c).2 = bareSites c := by
        intro c
        rcases c with i | k <;> rfl
      show (Partition.single L).meeting (bareSites b) = (Partition.single L).meeting (bareSites b')
      rw [← hb, ← hb, hn]
    · exact absurd (congrArg I1FRun.Atom.bare hjj) (by simp [imgA])
    · exact absurd (congrArg I1FRun.Atom.bare hjj) (by simp [imgA])
    · have ht : i.1.val = i'.1.val := congrArg I1FRun.Atom.tag hjj
      have hii : i = i' := Subtype.ext (Fin.ext ht)
      rw [hii]
  · -- cores
    rw [hcores]
    unfold coreList regIn
    rw [hF]
    rfl
  · intro i hi
    rw [phys_fstart']
    exact hrec _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)))
  · intro q hq
    rw [phys_fstart']
    exact hrec _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩)))
  · rw [hU4]
    rfl

/-- **(X2) at the start**: no table, no core. -/
theorem tabCoh_fstart (P : PX.Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (L : ℕ)
    (plus : Config L) (F : PP.Reg) (hF : F.cores = []) :
    TabCoh (fstart P n ω o L μ plus).st F where
  reg := fun j K ρ hj => by rcases j with b | i <;> cases hj
  ex := fun Pc hPc => by rw [hF] at hPc; exact absurd hPc List.not_mem_nil
  uniq := fun j _ K hj => by
    obtain ⟨ρ, hρ⟩ := hj
    rcases j with b | i <;> cases hρ

/-- **The start inputs of `I1TRun.covT_wRun` for `𝔚` from the prefix**: `CovT` and (X2) at clock `0`,
at ANY parameters, every mask, sample, offset, plus label, history. -/
theorem start_wRunP (par : I1FRun.Params) (W : I1WRun.WPar) (D : PX.RS.Diag L) (n : Numerics)
    (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (plus : Config L) (H : I1Hist.Hist) :
    CovT par (I1WRun.wRunP W D n μ ω o plus H 0).Y (I1WRun.wRunP W D n μ ω o plus H 0).F
      (I1WRun.wRunP W D n μ ω o plus H 0).gt ∧
    TabCoh (I1WRun.wRunP W D n μ ω o plus H 0).Y.st (I1WRun.wRunP W D n μ ω o plus H 0).F :=
  ⟨covT_fstart par W.P n μ ω o L plus _ rfl _, tabCoh_fstart W.P n μ ω o L plus _ rfl⟩

end I1KStartT
