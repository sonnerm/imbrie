import imbrie.QPT2Cover
import imbrie.QLRun
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2RL
import imbrie.I1RLDefs

/-! # QULeftMech · the left boundary bond `J_{−1}` and the Type II local sample (the mechanism)

Round QU (2026-12-07), worker QULeft; log `QU_LEFT_log.md`.

The volume Hamiltonian `boxHam γ ω 0 L` keeps both exterior spins frozen at `+1`: its bond term at
`k = 0` is `J_{−1} Z_0` (`ImbrieModel.bareEnergy`, `PX.bareTerm ω 0 (inr 0)`). Each step of the
mechanism reported in `QU_T2RL_log.md` §1 is a lemma here, on the actual definitions.

* **The boundary atom.** `bareTerm_inr_zero_apply`: `bareTerm ω 0 (inr 0) = diag(J_{−1} r_s)` with
  `r_s = rightSpin s 0 = ±1`. NO other atom of a start has kind `bare (inr 0)` (`start_kind_bare`).
  Its support is `{0}` (`aSupp_boundary`).
* **Which keys are clipped.** `key_lo`: the Type II key of a principal has
  `lo e = max(ctxG.lo − (h + 1), 0) − 1`; `key_lo_eq_neg_one_iff`: `lo e = −1` iff the context starts
  at or below `reach + 1`; `ctx_zero_left`: in particular whenever the context contains site `0`.
  `neg_one_not_mem_Qu`: `−1 ∉ Qu e` for EVERY Type II key.
* **The local sample drops the bond.** `ext_bond_neg_one`: `−1 ∉ Q → J_{−1}(ext Q ω) = 0`.
* **No local relation across it.** `op_eq_of_locEq` (an atom of unique kind inside `K` keeps its
  operator under `LocEq K`); `bond_eq_of_locEq_wRunPC`: a `LocEq K` between the clock-0 states of two
  completed runs, with `0 ∈ K`, forces equal `J_{−1}`, so `not_locEq_wRunPC` and
  `not_locEq_fullRun_frun` refute `LocEq K` when `J_{−1}` differs.

Everything here is proved; nothing is a hypothesis. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2RL QPT2Cover
open Birth.Stage (Numerics)

namespace QULeftMech

open I1RLDefs QLRun

variable {L : ℕ}

/-! ## The boundary atom `J_{−1} Z_0` -/

/-- `rightSpin s k = ±1`, in particular nonzero. -/
theorem rightSpin_ne_zero (s : Config L) (k : Fin (L + 1)) : rightSpin s k ≠ 0 := by
  have hs : ∀ b : Fin 2, spinSign b ≠ 0 := fun b => by
    unfold spinSign; split_ifs <;> norm_num
  unfold rightSpin
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp
  · simpa using hs (s i)

/-- **The boundary atom** `bareTerm ω 0 (inr 0) = diag(J_{−1}(ω) · rightSpin s 0)`: the bond term of
`boxHam` at `k = 0`, between the frozen exterior spin (`leftSpin s 0 = 1`) and site `0`. -/
theorem bareTerm_inr_zero_apply (ω : Disorder) (s : Config L) :
    bareTerm ω 0 (Sum.inr (0 : Fin (L + 1))) s s = ((bond ω (-1) * rightSpin s 0 : ℝ) : ℂ) := by
  simp [bareTerm, leftSpin]

/-- The boundary atom determines `J_{−1}`. -/
theorem bond_eq_of_bareTerm_eq {ω ω' : Disorder}
    (h : (bareTerm ω' 0 (Sum.inr (0 : Fin (L + 1))) : Op L) = bareTerm ω 0 (Sum.inr 0)) :
    bond ω' (-1) = bond ω (-1) := by
  have h1 := congrFun (congrFun h (fun _ => 0)) (fun _ => 0)
  rw [bareTerm_inr_zero_apply, bareTerm_inr_zero_apply] at h1
  have h2 : bond ω' (-1) * rightSpin (fun _ => (0 : Fin 2)) (0 : Fin (L + 1)) =
      bond ω (-1) * rightSpin (fun _ => (0 : Fin 2)) (0 : Fin (L + 1)) := by exact_mod_cast h1
  exact mul_right_cancel₀ (rightSpin_ne_zero _ _) h2

/-! ## The boundary atom in every start -/

section Start
variable {P : Params} {n : Numerics} {μ : ℤ → Bool} {ω : Disorder} {o : ℤ} {plus : Config L}

/-- **The kind `bare b` is the kind of exactly one atom of a start**: the atom `inl b` (the other
atoms are bare terms of other sources or positive atoms, `I1ZDefs.kindR`). -/
theorem start_kind_bare (b : Fin L ⊕ Fin (L + 1)) (j : (FC.startStYm P n μ ω o L plus).aIdx)
    (h : I1ZDefs.eraseρ ((FC.startStYm P n μ ω o L plus).atom j).kind = AtomKind.bare b) :
    j = Sum.inl b := by
  change (Fin L ⊕ Fin (L + 1)) ⊕ I1YDefs.PosIdxY (FC.sOutYm P μ o L) at j
  rcases j with b' | i
  · cases h
    rfl
  · cases h

/-- The singleton partition: the cells meeting `S` cover exactly `S`. -/
theorem single_phys_meeting (S : Finset (Fin L)) :
    (Partition.single L).phys ((Partition.single L).meeting S) = S := by
  ext x
  rw [Partition.mem_phys]
  simp only [Partition.meeting, Finset.mem_filter, Finset.mem_univ, true_and]
  have hc : (Partition.single L).cell ((Partition.single L).cellOf x) = {x} := by
    have h1 := (Partition.single L).mem_cellOf x
    rw [Partition.single_cell] at h1 ⊢
    have h2 : x = (Partition.single L).cellOf x := Finset.eq_of_mem_singleton h1
    exact congrArg (fun y : Fin L => ({y} : Finset (Fin L))) h2.symm
  rw [hc]
  constructor
  · rintro ⟨y, hy⟩
    rw [Finset.mem_inter, Finset.mem_singleton] at hy
    exact hy.1 ▸ hy.2
  · intro hx
    exact ⟨x, Finset.mem_inter.2 ⟨Finset.mem_singleton_self x, hx⟩⟩

theorem bareSites_inr_zero (hL : 0 < L) : bareSites (L := L) (Sum.inr 0) = {⟨0, hL⟩} := by
  ext i
  rw [mem_bareSites_inr, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · simp at h
    · exact Fin.ext h
  · rintro rfl
    right
    rfl

/-- **The support of the boundary atom of a formal start is `{0}`.** -/
theorem aSupp_boundary (hL : 0 < L) :
    aSupp (FC.fstartY P n μ ω o L plus) (Sum.inl (Sum.inr 0)) = {⟨0, hL⟩} := by
  show (Partition.single L).phys ((Partition.single L).meeting (bareSites (Sum.inr 0))) ∪
    bareSites (Sum.inr 0) = _
  rw [single_phys_meeting, Finset.union_self, bareSites_inr_zero hL]

end Start

/-! ## Which Type II keys are clipped at the left end -/

/-- The left end of the residual box `Q_g = RP.boxG` at origin `0`: `max(ctxG.lo − (h + 1), 0)`. -/
theorem boxG_lo (bp : BoxPar) (P : Params) (R : PP.Reg) (X : State L) (i : X.ord.idx) :
    (boxG bp P 0 R X i).lo = max ((ctxG P R X i).lo - ((reach bp P X.k + 1 : ℕ) : ℤ)) 0 := by
  simp [boxG, boxOf, Birth.Geometry.Ival.clip, Birth.Geometry.Ival.ofEnds, Birth.Geometry.Ival.pad,
    absIv]

/-- **The left end of a Type II key**: `lo e = max(ctxG.lo − (reach + 1), 0) − 1`. -/
theorem key_lo (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (i : (St F γ ω L j).ord.idx) :
    CD.lo (key F γ ω L j i) = max ((ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i).lo -
      ((reach F.bp (F.Pr γ ω) (St F γ ω L j).k + 1 : ℕ) : ℤ)) 0 - 1 := by
  show (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).lo - 1 = _
  rw [boxG_lo]

/-- **The keys clipped at the left end**: `lo e = −1` iff the principal's context starts at or below
`reach + 1`. -/
theorem key_lo_eq_neg_one_iff (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (St F γ ω L j).ord.idx) :
    CD.lo (key F γ ω L j i) = -1 ↔ (ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i).lo ≤
      ((reach F.bp (F.Pr γ ω) (St F γ ω L j).k + 1 : ℕ) : ℤ) := by
  rw [key_lo, max_def]
  split_ifs <;> omega

/-- A principal whose context reaches site `0` has a left-clipped key. -/
theorem ctx_zero_left (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (i : (St F γ ω L j).ord.idx)
    (h0 : (ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i).lo ≤ 0) :
    CD.lo (key F γ ω L j i) = -1 :=
  (key_lo_eq_neg_one_iff F γ ω L j i).2 (h0.trans (Nat.cast_nonneg _))

theorem key_lo_ge (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (i : (St F γ ω L j).ord.idx) :
    -1 ≤ CD.lo (key F γ ω L j i) := by
  rw [key_lo]
  have := le_max_right ((ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i).lo -
      ((reach F.bp (F.Pr γ ω) (St F γ ω L j).k + 1 : ℕ) : ℤ)) 0
  omega

theorem key_hi_ge (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (i : (St F γ ω L j).ord.idx) :
    CD.lo (key F γ ω L j i) + 1 ≤ CD.hi (key F γ ω L j i) := by
  show (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).lo - 1 + 1 ≤
    (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).hi
  unfold Birth.Geometry.Ival.hi
  omega

/-- **`−1` is never a site of the uncollared box** of a Type II key. -/
theorem neg_one_not_mem_Qu (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (St F γ ω L j).ord.idx) : (-1 : ℤ) ∉ Qu (key F γ ω L j i) := by
  have := key_lo_ge F γ ω L j i
  simp only [Qu, Finset.mem_Icc]
  omega

/-! ## The local sample drops `J_{−1}` -/

/-- **`ext Q ω` has `J_{−1} = 0`** when `−1 ∉ Q`. -/
theorem ext_bond_neg_one {Q : Finset ℤ} (hQ : (-1 : ℤ) ∉ Q) (ω : Disorder) :
    bond (ext Q ω) (-1) = 0 := by
  rw [ext_apply]
  simp [bond, hQ]

/-! ## No local relation across the boundary atom -/

/-- **An atom of unique kind inside `K` keeps its operator under `LocEq K`**: if `j0` lies in `K`
and `j0'` is the only atom of `Y'` with `j0`'s kind, then their operators agree. -/
theorem op_eq_of_locEq {K : Finset (Fin L)} {Y Y' : GState L} (h : LocEq K Y Y') (j0 : Y.st.aIdx)
    (hK : aSupp Y j0 ⊆ K) (j0' : Y'.st.aIdx)
    (huniq : ∀ k : Y'.st.aIdx, I1ZDefs.eraseρ (Y'.st.atom k).kind =
      I1ZDefs.eraseρ (Y.st.atom j0).kind → k = j0') :
    (Y'.st.atom j0').op = (Y.st.atom j0).op := by
  obtain ⟨e, hv⟩ := h
  have h1 : (e.ea ⟨j0, hK⟩).1 = j0' := huniq _ (e.ea_kind ⟨j0, hK⟩)
  rw [← h1]
  exact hv.atom ⟨j0, hK⟩

/-- **`LocEq` between the clock-0 states of two completed runs** (`FC.wRunPC … 0`, the states read
by `row_loc`, `RowLocIn` and `T2Runs` at `t = 0`) at a box containing site `0` forces equal
`J_{−1}`. -/
theorem bond_eq_of_locEq_wRunPC {par par' : I1FRun.Params} {W W' : I1WRun.WPar} {D D' : Diag L}
    {n n' : Numerics} {μ μ' : ℤ → Bool} {ω ω' : Disorder} {plus plus' : Config L}
    {H H' : I1Hist.Hist} {K : Finset (Fin L)} (hL : 0 < L) (hK : (⟨0, hL⟩ : Fin L) ∈ K)
    (h : LocEq K (FC.wRunPC par W D n μ ω 0 plus H 0).Y (FC.wRunPC par' W' D' n' μ' ω' 0 plus' H' 0).Y) :
    bond ω' (-1) = bond ω (-1) := by
  have hsub : aSupp (FC.wRunPC par W D n μ ω 0 plus H 0).Y (Sum.inl (Sum.inr 0)) ⊆ K := by
    have e : aSupp (FC.wRunPC par W D n μ ω 0 plus H 0).Y (Sum.inl (Sum.inr 0)) = {⟨0, hL⟩} :=
      aSupp_boundary (P := W.P) (n := n) (μ := μ) (ω := ω) (o := 0) (plus := plus) hL
    rw [e]
    exact Finset.singleton_subset_iff.2 hK
  exact bond_eq_of_bareTerm_eq (op_eq_of_locEq h (Sum.inl (Sum.inr 0)) hsub (Sum.inl (Sum.inr 0))
    (fun k hk => start_kind_bare (Sum.inr 0) k hk))

/-- **No `LocEq` across different `J_{−1}`: two completed runs at clock `0`.** -/
theorem not_locEq_wRunPC {par par' : I1FRun.Params} {W W' : I1WRun.WPar} {D D' : Diag L}
    {n n' : Numerics} {μ μ' : ℤ → Bool} {ω ω' : Disorder} {plus plus' : Config L}
    {H H' : I1Hist.Hist} {K : Finset (Fin L)} (hL : 0 < L) (hK : (⟨0, hL⟩ : Fin L) ∈ K)
    (hJ : bond ω (-1) ≠ bond ω' (-1)) :
    ¬ LocEq K (FC.wRunPC par W D n μ ω 0 plus H 0).Y (FC.wRunPC par' W' D' n' μ' ω' 0 plus' H' 0).Y :=
  fun h => hJ (bond_eq_of_locEq_wRunPC hL hK h).symm

/-- **The Type II instance**: at a box containing site `0`, the full run and the class's run at
`ext Q ω` (`−1 ∉ Q`) are not `LocEq` at clock `0` when `J_{−1}(ω) ≠ 0`. -/
theorem not_locEq_fullRun_frun (T : T2Par) (F : RuleFam) (γ : ℝ) (hL : 0 < L) (ω : Disorder)
    (N : ℕ) {Q : Finset ℤ} (hQ : (-1 : ℤ) ∉ Q) (c : T2Class) (hJ : bond ω (-1) ≠ 0)
    {K : Finset (Fin L)} (hK : (⟨0, hL⟩ : Fin L) ∈ K) :
    ¬ LocEq K (fullRun T F γ L ω N 0).Y (frun T F γ L Q c (ext Q ω) 0).Y := by
  refine not_locEq_wRunPC hL hK ?_
  rw [ext_bond_neg_one hQ]
  exact hJ

end QULeftMech
