import imbrie.QPCIScGeo
import imbrie.QPCIScene
import imbrie.QPCIScAsm
import imbrie.QPRaise
import imbrie.ext.common.SiteOps

/-! # QPCIScRun (package SCENE): `QPCI.Scene` for the actual run

Round QA (2026-12-07), package **SCENE**. Log: `QP_SCENE_log.md`.

At a failing test of stage `j + 1` (`Z = passZ F γ ω L j`, `Q = B ∩ Λ = clip L B`,
`N = S_B ∩ Λ = clip L (guardS …)`), the replay `S U H U* S* = D + Σ_𝒢 F + Σ_𝒬 F` (CP2 (10),
`physH_replay`) is split as

* `A` = the birth matrix (assigned atoms, assigned pending records);
* `W_u` = unassigned atoms + ordinary/pending records whose booking/base misses `N`;
* `T₁` = `tailOp`: ordinary records meeting `N` and unassigned pending records meeting `N`,

and the frame `S = ∏_c S_c` is factored as `S_R S_N` (`S_N` the gates of the cells inside `N`).
`QPCI.Sc.sceneData_of_split` then gives `SceneData`. What is not proved here is collected in
`SceneHyp` (see its fields). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Matrix MBL MFI
open scoped Matrix.Norms.L2Operator
open ImbrieModel PX PX.PW PX.RS QPRaise

namespace QPCI.Sc

open ImbrieModel.IntervalAverage

variable {L : ℕ}

/-! ## Generic: products of commuting gates, tsums -/

theorem prod_split {M : Type*} [Monoid M] {ι : Type*} (f : ι → M) (q : ι → Bool) :
    ∀ l : List ι, (∀ a ∈ l, ∀ b ∈ l, Commute (f a) (f b)) →
      (l.map f).prod = ((l.filter (fun a => !q a)).map f).prod * ((l.filter q).map f).prod
  | [], _ => by simp only [List.map_nil, List.prod_nil, List.filter_nil, mul_one]
  | a :: l, hc => by
    have ih := prod_split f q l (fun x hx y hy =>
      hc x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
    cases hq : q a
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, hq, Bool.not_false,
        ↓reduceIte, Bool.false_eq_true, ih, mul_assoc]
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, hq, Bool.not_true,
        ↓reduceIte, Bool.false_eq_true, ih]
      have hcomm : Commute (f a) ((List.filter (fun a => !q a) l).map f).prod := by
        apply Commute.list_prod_right
        intro y hy
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        exact hc a (List.mem_cons_self) b (List.mem_cons_of_mem a (List.mem_filter.1 hb).1)
      rw [← mul_assoc, hcomm.eq, mul_assoc]

theorem supported_prod {T : Finset (Fin L)} {ι : Type*} (g : ι → unitaryGroup (Config L) ℂ) :
    ∀ l : List ι, (∀ a ∈ l, SupportedOn T (g a : Op L)) →
      SupportedOn T (((l.map g).prod : unitaryGroup (Config L) ℂ) : Op L)
  | [], _ => supportedOn_one T
  | a :: l, h => by
    rw [List.map_cons, List.prod_cons]
    exact SupportedOn.mul' (h a List.mem_cons_self)
      (supported_prod g l fun b hb => h b (List.mem_cons_of_mem a hb))

theorem supportedOn_tsum {ι : Type*} {S : Finset (Fin L)} {f : ι → Op L}
    (h : ∀ i, SupportedOn S (f i)) : SupportedOn S (∑' i, f i) := by
  by_cases hs : Summable f
  · intro j hj P
    show siteOp j P * _ = _ * siteOp j P
    rw [← hs.tsum_mul_left, ← hs.tsum_mul_right]
    exact tsum_congr fun i => (h i j hj P).eq
  · rw [tsum_eq_zero_of_not_summable hs]; exact supportedOn_zero S

theorem herm_tsum {ι : Type*} {f : ι → Op L} (h : ∀ i, (f i).IsHermitian) :
    (∑' i, f i).IsHermitian := by
  change star _ = _
  rw [tsum_star]
  exact tsum_congr fun i => (h i).eq

theorem summable_ite {ι : Type*} {f : ι → Op L} (hf : Summable fun i => ‖f i‖) (p : ι → Prop) :
    Summable fun i => if p i then f i else 0 :=
  Summable.of_norm_bounded hf fun i => by
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _

theorem summable_ite' {ι : Type*} {f : ι → Op L} (hf : Summable fun i => ‖f i‖) (p : ι → Prop) :
    Summable fun i => ‖if p i then 0 else f i‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by
    split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl) hf

theorem tsum_split {ι : Type*} {f : ι → Op L} (hf : Summable fun i => ‖f i‖) (p : ι → Prop) :
    ∑' i, f i = (∑' i, if p i then f i else 0) + ∑' i, if p i then 0 else f i := by
  rw [← (summable_ite hf p).tsum_add (Summable.of_norm_bounded hf fun i => by
    split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl)]
  exact tsum_congr fun i => by
    split_ifs
    · exact (add_zero _).symm
    · exact (zero_add _).symm

/-! ## The objects at a test -/

/-- `N = S_B ∩ Λ`: the sites of the guard. -/
abbrev NB (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (B : PP.Iv) : Finset (Fin L) :=
  clip L (guardS F γ ω L j B)

/-- Unassigned pending records (the assigned ones are in the birth matrix). -/
def pendU (P : PX.Params) (Z : GState L) (C : PP.Iv) (q : Z.st.pend.idx) : Op L :=
  if AsgPend P Z C q then 0 else (Z.st.pend.entry q).op

/-- An ordinary record whose booking meets `N`. -/
def MeetsO (Z : GState L) (N : Finset (Fin L)) (i : Z.st.ord.idx) : Prop :=
  (Z.st.part.phys (Z.st.ord.entry i).book ∩ N).Nonempty

/-- A pending record whose base meets `N`. -/
def MeetsP (Z : GState L) (N : Finset (Fin L)) (q : Z.st.pend.idx) : Prop :=
  (Z.st.part.phys (Z.st.pend.entry q).base ∩ N).Nonempty

/-- **The tail** `T₁` (CP2 `Rem_J`, here relative to `N = S_B ∩ Λ`): ordinary records meeting `N`
and unassigned pending records meeting `N`. -/
def tailOp (P : PX.Params) (Z : GState L) (C : PP.Iv) (N : Finset (Fin L)) : Op L :=
  (∑' i, if MeetsO Z N i then (Z.st.ord.entry i).op else 0) +
    ∑' q, if MeetsP Z N q then pendU P Z C q else 0

/-- The retained unassigned part `W_u`. -/
def restOp (P : PX.Params) (Z : GState L) (C B : PP.Iv) (N : Finset (Fin L)) : Op L :=
  (∑ a ∈ Finset.univ.filter (fun a => ¬ AsgAtom Z B a), (Z.st.atom a).op) +
    (∑' i, if MeetsO Z N i then 0 else (Z.st.ord.entry i).op) +
    ∑' q, if MeetsP Z N q then 0 else pendU P Z C q

/-- The context of a failing test (as in `QPCI.Scene`). -/
def AtTest (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (C B : PP.Iv) (R1 : PP.Reg) : Prop :=
  AJGood.UnitBox ω ∧ F.HardIn L ω ∧ TestCtx F γ ω L j C B R1

/-- **What `Scene` still needs from the run** (each field at every failing test). -/
structure SceneHyp (F : QPRun.RuleFam) (γ : ℝ) (c : CIPar) : Prop where
  /-- CP2 (24), S-frame form: the strips are inside the `K_cmp a` collar. -/
  ks_le : c.Ks ≤ F.bp.Kcmp
  /-- `S_B ∩ Λ` is a union of current cells (CP2 §3: the guard is a union of old cells; RS G5:
  `guardIv` is a `snap`). -/
  cells : ∀ L ω j C B R1, AtTest F γ ω L j C B R1 → ∀ c,
    ((passZ F γ ω L j).st.part.cell c ∩ NB F γ ω L j B).Nonempty →
      (passZ F γ ω L j).st.part.cell c ⊆ NB F γ ω L j B
  /-- CP2 §3 (closure geometry + CP-P3): an assigned (low) pending record lies inside `B`. -/
  pend_in : ∀ L ω j C B R1, AtTest F γ ω L j C B R1 → ∀ q,
    AsgPend (F.Pr γ ω) (passZ F γ ω L j) C q →
      (passZ F γ ω L j).st.part.phys ((passZ F γ ω L j).st.pend.entry q).base ⊆ clip L B
  /-- CP2 §3 last paragraph (frozen guard): an unassigned table acts trivially on `B ∩ Λ`. -/
  table_off : ∀ L ω j C B R1, AtTest F γ ω L j C B R1 → ∀ a K ρ,
    ((passZ F γ ω L j).st.atom a).kind = .table K ρ → ¬ (K ∩ clip L B).Nonempty →
      SupportedOn (clip L B)ᶜ ((passZ F γ ω L j).st.atom a).op
  /-- CP2 (22) with §6.3: the tail. -/
  tail : ∀ L ω j C B R1, AtTest F γ ω L j C B R1 → ∀ n : ℕ,
    (n : ℤ) = (JB F γ ω L j B).hi - (JB F γ ω L j B).lo + 1 →
      ‖tailOp (F.Pr γ ω) (passZ F γ ω L j) C (NB F γ ω L j B)‖ ≤
        c.Crem * n * c.Gbar ^ (F.P γ).a (j + 2)

/-! ## Atoms -/

section Atoms
variable {P : PX.Params} {ω : Disorder} {Z : GState L}

theorem phys_off {N : Finset (Fin L)} {bk : Finset (Fin Z.st.part.n)}
    (h : ¬ ∃ c ∈ bk, (Z.st.part.cell c ∩ N).Nonempty) : Z.st.part.phys bk ⊆ Nᶜ := by
  intro i hi
  rw [Finset.mem_compl]
  intro hiN
  rw [Partition.mem_phys] at hi
  exact h ⟨_, hi, i, Finset.mem_inter.2 ⟨Z.st.part.mem_cellOf i, hiN⟩⟩

/-- An unassigned bare or positive atom acts trivially on `B ∩ Λ`. -/
theorem atom_off (hI : InterWF P ω 0 Z.inter) (B : PP.Iv) (a : Z.st.aIdx)
    (hna : ¬ AsgAtom Z B a) (hnt : ¬ (Z.st.atom a).IsTable) :
    SupportedOn (clip L B)ᶜ (Z.st.atom a).op := by
  cases hk : (Z.st.atom a).kind with
  | bare src =>
    have hb : (Z.st.atom a).op = bareTerm ω 0 src ∧
        (Z.st.atom a).book = Z.st.part.meeting (bareSites src) := hI.j0.bare a src hk
    simp only [AsgAtom, hk] at hna
    rw [hb.1]
    refine SupportedOn.mono (bareTerm_supported ω 0 src) ?_
    refine (Z.st.part.subset_phys_meeting _).trans ?_
    rw [← hb.2]; exact phys_off hna
  | pos p x α I0 =>
    have hp := hI.j2.pos a p x α I0 hk
    simp only [AsgAtom, hk] at hna
    exact SupportedOn.mono hp.1 (phys_off hna)
  | table K ρ => exact absurd ⟨K, ρ, hk⟩ hnt

/-- An assigned atom is supported on `N` (bare and positive: `asgSites ⊆ S_B`; tables: their
cell meets `B`, hence lies in `N` when `N` is a union of cells). -/
theorem atom_in (hI : InterWF P ω 0 Z.inter) (R : PP.Reg) (B : PP.Iv)
    (hcells : ∀ c, (Z.st.part.cell c ∩ clip L (guardIv Z R B)).Nonempty →
      Z.st.part.cell c ⊆ clip L (guardIv Z R B))
    (hQN : clip L B ⊆ clip L (guardIv Z R B)) (a : Z.st.aIdx) (ha : AsgAtom Z B a) :
    SupportedOn (clip L (guardIv Z R B)) (Z.st.atom a).op := by
  have hsites : ∀ (ht : ¬ (Z.st.atom a).IsTable),
      Z.st.part.phys (Z.st.atom a).book ⊆ clip L (guardIv Z R B) := by
    intro ht
    refine Finset.Subset.trans ?_ (I1UBirth.asgSites_sub_guard Z R B)
    intro i hi
    unfold asgSites
    rw [Finset.mem_biUnion]
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, ht⟩, hi⟩
  cases hk : (Z.st.atom a).kind with
  | bare src =>
    have hb : (Z.st.atom a).op = bareTerm ω 0 src ∧
        (Z.st.atom a).book = Z.st.part.meeting (bareSites src) := hI.j0.bare a src hk
    have ht : ¬ (Z.st.atom a).IsTable := by
      rintro ⟨K, ρ, hK⟩; rw [hk] at hK; cases hK
    rw [hb.1]
    refine SupportedOn.mono (bareTerm_supported ω 0 src) ?_
    refine (Z.st.part.subset_phys_meeting _).trans ?_
    rw [← hb.2]; exact hsites ht
  | pos p x α I0 =>
    have ht : ¬ (Z.st.atom a).IsTable := by
      rintro ⟨K, ρ, hK⟩; rw [hk] at hK; cases hK
    exact SupportedOn.mono (hI.j2.pos a p x α I0 hk).1 (hsites ht)
  | table K ρ =>
    obtain ⟨c, -, hsup, hKc⟩ := hI.j8.table a K ρ hk
    have hKB : (K ∩ clip L B).Nonempty := by
      unfold AsgAtom at ha; rw [hk] at ha; exact ha
    obtain ⟨i, hi⟩ := hKB
    have hiN : i ∈ Z.st.part.cell c ∩ clip L (guardIv Z R B) :=
      Finset.mem_inter.2 ⟨hKc (Finset.mem_inter.1 hi).1, hQN (Finset.mem_inter.1 hi).2⟩
    exact SupportedOn.mono hsup (hcells c ⟨i, hiN⟩)

end Atoms

/-! ## The frame factorization -/

theorem frame_split {Z : GState L} (hJ1 : J1 Z.st) (N : Finset (Fin L))
    (hcells : ∀ c, (Z.st.part.cell c ∩ N).Nonempty → Z.st.part.cell c ⊆ N) :
    ∃ SN SR : unitaryGroup (Config L) ℂ, SupportedOn N (SN : Op L) ∧
      SupportedOn Nᶜ (SR : Op L) ∧ Z.st.S = SR * SN := by
  set Pt := Z.st.part
  set g := Z.st.gate
  let q : Fin Pt.n → Bool := fun c => decide (Pt.cell c ⊆ N)
  have hS : Z.st.S = ((List.finRange Pt.n).map g).prod := by
    show ((List.ofFn fun j => (Pt.cell j, g j)).map Prod.snd).prod = _
    rw [List.map_ofFn, List.ofFn_eq_map]
    rfl
  have hc : ∀ a ∈ List.finRange Pt.n, ∀ b ∈ List.finRange Pt.n, Commute (g a) (g b) := by
    intro a _ b _
    by_cases hab : a = b
    · rw [hab]
    · have h := commute_disj (hJ1.gate a) (hJ1.gate b) (Pt.cell_disjoint hab)
      exact Subtype.ext h.eq
  refine ⟨((List.finRange Pt.n).filter q |>.map g).prod,
    ((List.finRange Pt.n).filter (fun a => !q a) |>.map g).prod, ?_, ?_, ?_⟩
  · apply supported_prod
    intro a ha
    have : Pt.cell a ⊆ N := of_decide_eq_true (List.mem_filter.1 ha).2
    exact SupportedOn.mono (hJ1.gate a) this
  · apply supported_prod
    intro a ha
    have hn : ¬ Pt.cell a ⊆ N := of_decide_eq_false ((Bool.not_eq_true' _).mp (List.mem_filter.1 ha).2)
    refine SupportedOn.mono (hJ1.gate a) ?_
    intro i hi
    rw [Finset.mem_compl]
    intro hiN
    exact hn (hcells a ⟨i, Finset.mem_inter.2 ⟨hi, hiN⟩⟩)
  · rw [hS]; exact prod_split g q _ hc

/-! ## The scene -/

/-- **`QPCI.Scene` for the actual run** from `LegalRunHyp` and `SceneHyp`. -/
theorem scene_run {C0 θ0 β' : ℝ} {K : Count.Consts} {F : QPRun.RuleFam} {γ : ℝ} {c : CIPar}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K) (hs : SceneHyp F γ c) : Scene F γ c := by
  refine ⟨fun L ω hu hh j C B R1 ctx n I hIs hnZ e => ?_⟩
  have hat : AtTest F γ ω L j C B R1 := ⟨hu, hh, ctx⟩
  set Z := passZ F γ ω L j with hZ
  set P := F.Pr γ ω with hP
  set N := NB F γ ω L j B with hN
  have hI : InterWF P ω 0 Z.inter := passZ_interWF h hu L j
  have hcells := hs.cells L ω j C B R1 hat
  -- geometry
  have hQN : clip L B ⊆ N := by
    refine (clip_mono (I1UBirth.sub_snap (F.runAt γ ω L j).2.cells B)).trans ?_
    refine (clip_mono (sub_hullS _ (asgSites Z B))).trans ?_
    exact clip_mono (I1UBirth.sub_snap (F.runAt γ ω L j).2.cells _)
  obtain ⟨hNJ, hNs⟩ := guard_window I (guardS F γ ω L j B)
    (Nat.mul_le_mul_right ((F.P γ).a (j + 1)) hs.ks_le) hIs hnZ
  -- frame
  obtain ⟨SN, SR, hSN, hSR, hSeq⟩ := frame_split hI.j1 N hcells
  -- the pieces
  have hsumO : Summable fun i => ‖(Z.st.ord.entry i).op‖ := hI.j9.sum_ord
  have hsumP : Summable fun q => ‖(Z.st.pend.entry q).op‖ := hI.j9.sum_pend
  have hsumU : Summable fun q => ‖pendU P Z C q‖ := summable_ite' hsumP _
  have hrep := physH_replay h hu L j
  have hD : Z.st.D = (∑ a ∈ Finset.univ.filter (fun a => AsgAtom Z B a), (Z.st.atom a).op) +
      ∑ a ∈ Finset.univ.filter (fun a => ¬ AsgAtom Z B a), (Z.st.atom a).op :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hPend : ∑' q, (Z.st.pend.entry q).op =
      (∑' q, if AsgPend P Z C q then (Z.st.pend.entry q).op else 0) + ∑' q, pendU P Z C q :=
    tsum_split hsumP _
  have hX : physH F γ ω L j = star ((SR : Op L) * SN) *
      (birthOp P Z C B + restOp P Z C B N + tailOp P Z C N + 0) * ((SR : Op L) * SN) := by
    rw [hrep]
    have hSc : ((Z.st.S : unitaryGroup (Config L) ℂ) : Op L) = (SR : Op L) * SN := by
      rw [hSeq]; rfl
    rw [hSc]
    congr 2
    rw [hD, hPend, tsum_split hsumO (MeetsO Z N), tsum_split hsumU (MeetsP Z N)]
    unfold birthOp restOp tailOp
    abel
  -- properties of the birth matrix
  have hJ0 := hI.j0
  have hA : (birthOp P Z C B).IsHermitian :=
    birthOp_herm P Z C B (fun a => hJ0.atom_herm a) (fun q => (hJ0.pend q).1)
  have hAN : SupportedOn N (birthOp P Z C B) := by
    unfold birthOp
    refine SupportedOn.add' (SupportedOn.sum' _ fun a ha => ?_) (supportedOn_tsum fun q => ?_)
    · exact atom_in hI _ B hcells hQN a (Finset.mem_filter.1 ha).2
    · split_ifs with hq
      · exact SupportedOn.mono (SupportedOn.mono (hI.j2.pend q).1 (hs.pend_in L ω j C B R1 hat q hq))
          hQN
      · exact supportedOn_zero _
  have hAQ : FibOn (clip L B) (birthOp P Z C B) := by
    unfold birthOp
    refine FibOn.add (FibOn.sum _ fun a _ => fibOn_of_diag (hI.j9.diag a)) (FibOn.tsum fun q => ?_)
    split_ifs with hq
    · exact fibOn_of_supported
        (SupportedOn.mono (hI.j2.pend q).1 (hs.pend_in L ω j C B R1 hat q hq))
    · exact FibOn.zero
  -- properties of the rest
  have hQc : Disjoint (clip L B)ᶜ (clip L B) := disjoint_compl_left
  have hNcQ : Disjoint Nᶜ (clip L B) := by
    rw [Finset.disjoint_left]; intro j hj hq; exact (Finset.mem_compl.1 hj) (hQN hq)
  have hoffO : ∀ i, ¬ MeetsO Z N i → SupportedOn Nᶜ (Z.st.ord.entry i).op := by
    intro i hi
    refine SupportedOn.mono (hI.j2.ord i).1 ?_
    intro x hx; rw [Finset.mem_compl]; intro hxN; exact hi ⟨x, Finset.mem_inter.2 ⟨hx, hxN⟩⟩
  have hoffP : ∀ q, ¬ MeetsP Z N q → SupportedOn Nᶜ (pendU P Z C q) := by
    intro q hq
    unfold pendU
    split_ifs
    · exact supportedOn_zero _
    · refine SupportedOn.mono (hI.j2.pend q).1 ?_
      intro x hx; rw [Finset.mem_compl]; intro hxN; exact hq ⟨x, Finset.mem_inter.2 ⟨hx, hxN⟩⟩
  have hpendUh : ∀ q, (pendU P Z C q).IsHermitian := fun q => by
    unfold pendU; split_ifs
    · exact isHermitian_zero
    · exact (hJ0.pend q).1
  have hWu : (restOp P Z C B N).IsHermitian := by
    unfold restOp
    refine IsHermitian.add (IsHermitian.add ?_ (herm_tsum fun i => ?_)) (herm_tsum fun q => ?_)
    · change star _ = _
      rw [star_sum]
      exact Finset.sum_congr rfl fun a _ => (hJ0.atom_herm a).eq
    · split_ifs
      · exact isHermitian_zero
      · exact (hJ0.ord i).1
    · split_ifs
      · exact isHermitian_zero
      · exact hpendUh q
  have hWuN : AgreeOn N (restOp P Z C B N) := by
    unfold restOp
    refine AgreeOn.add (AgreeOn.add (AgreeOn.sum _ fun a _ => agreeOn_of_diag (hI.j9.diag a))
      (AgreeOn.tsum fun i => ?_)) (AgreeOn.tsum fun q => ?_)
    · split_ifs with hi
      · exact AgreeOn.zero
      · exact agreeOn_of_supported (hoffO i hi)
    · split_ifs with hq
      · exact AgreeOn.zero
      · exact agreeOn_of_supported (hoffP q hq)
  have hWuQ : QTriv (clip L B) (restOp P Z C B N) := by
    unfold restOp
    refine QTriv.add (QTriv.add (QTriv.sum _ fun a ha => ?_) (QTriv.tsum fun i => ?_))
      (QTriv.tsum fun q => ?_)
    · have hna := (Finset.mem_filter.1 ha).2
      by_cases ht : (Z.st.atom a).IsTable
      · obtain ⟨K', ρ, hk⟩ := ht
        have hK : ¬ (K' ∩ clip L B).Nonempty := by
          intro hne; apply hna; unfold AsgAtom; rw [hk]; exact hne
        exact qTriv_of_supported (hs.table_off L ω j C B R1 hat a K' ρ hk hK) hQc
      · exact qTriv_of_supported (atom_off hI B a hna ht) hQc
    · split_ifs with hi
      · exact QTriv.zero
      · exact qTriv_of_supported (hoffO i hi) hNcQ
    · split_ifs with hq
      · exact QTriv.zero
      · exact qTriv_of_supported (hoffP q hq) hNcQ
  have hT0 : localize (LLAStep.sites I) (star ((SR : Op L) * SN) * (0 : Op L) * ((SR : Op L) * SN)) =
      ((0 : ℝ) : ℂ) • 1 := by
    simp only [mul_zero, zero_mul, ImbrieModel.IntervalAverage.localize_zero, Complex.ofReal_zero,
      zero_smul]
  exact sceneData_of_split I hQN hNJ hNs SN SR hSN hSR hX hA hAN hAQ hWu hWuN hWuQ
    (hs.tail L ω j C B R1 hat n hnZ) 0 hT0 e

end QPCI.Sc
