import imbrie.QUNvRes
import imbrie.I1RLDefs
import imbrie.QULocNF
import imbrie.QUNearDef
import imbrie.QUNearAlg

/-! # QPS2ICol · the completed pass in column form, every item kind (S2 induction, milestone 1, (I1))

`QA_ROADMAP.md` item S2; log `QP_S2I_log.md` §1. `QUNv.pass_item` gives, for every item of the output of
`PX.FC.cpassC` (old atoms, promoted atoms, unselected records, ordinary words over every seed kind, old
pending records, residuals, `Q`-words, `Z`/`R`-words) a scalar bound `Bds.bA/bO/bP` that is a fixed
formula in the input bounds `ηa, ηo, ηp, ηd, rs, ηR` (with the sizes `No, Np, Nd, Ms, NR` fixed). This file
shows that every one of these formulas is LINEAR in the input bounds, so that the per-item invariant's
column form passes through the pass with the SAME formula applied column by column.

* `PCol P Y`: one column of input coefficients (atoms `ca`, ordinary `co`, pending `cp`, split `cd`, relative
  shell move `cr`, residual `cR`); `PSz P Y`: the sizes (not column-indexed);
  `PCol.lin cols d U = Σ_b U b · d b`; `PCol.bds S c : QUNv.Bds`.
* `wf_lin`, `seedB_lin`, `bA_lin`, `bO_lin`, `bP_lin`: the output bound of the combination is the
  combination of the output bounds.
* **`pass_cols`**: under `QUNv.Hyp` for the combined bounds, every output item moves by at most
  `Σ_b (output coefficient of column b) · d_b`: (I1) of `ItemInv` after the pass, for every item kind;
  `outA/outO/outP` are the new coefficients; `outA_nonneg` … nonnegativity.
* **`res_loc`** (the residual with the energy column LOCALIZED): QUNv's `resB` charges the residual of `g`
  with `‖D′‖` and `‖D′ − D‖` (the whole reference: volume-extensive). If the capped shells of `g` (both
  sides) commute with every atom outside a finite set `S` (the atoms meeting their support), then
  `‖R′_g − R_g‖ ≤ ηo + ηd + 2 (Σ_x rs Ms) N_S + 2 (Σ_x Ms) Σ_{j ∈ S} ηa_j` with `N_S ≥ ‖Σ_{j∈S} a′_j‖`:
  the residual reads only the atoms meeting it. `resLB` is linear in the inputs (`resLB_lin`).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QPS2

open MBL ImbrieModel PX PX.PW I1RLDefs QULocNF QUNear QUNearAlg QUNv

variable {L : ℕ}

/-! ## 1. Columns of input coefficients -/

section Col
variable {P : Params} {Y : GState L}

/-- **One column of input coefficients of a pass.** -/
structure PCol (P : Params) (Y : GState L) where
  ca : Y.st.aIdx → ℝ
  co : Y.st.ord.idx → ℝ
  cp : Y.st.pend.idx → ℝ
  cd : Y.st.ord.idx → ℝ
  cr : AccN P Y.st (lF P Y) → ℝ
  cR : Y.st.ord.idx → ℝ

/-- **The sizes of a pass** (partner sizes and shell majorants; not column-indexed). -/
structure PSz (P : Params) (Y : GState L) where
  No : Y.st.ord.idx → ℝ
  Np : Y.st.pend.idx → ℝ
  Nd : Y.st.ord.idx → ℝ
  Ms : AccN P Y.st (lF P Y) → ℝ
  NR : Y.st.ord.idx → ℝ

/-- The `QUNv` bounds of one column (no shifts). -/
def PCol.bds (S : PSz P Y) (c : PCol P Y) : Bds P Y where
  sa := fun _ => 0
  ηa := c.ca
  ηo := c.co
  No := S.No
  ηp := c.cp
  Np := S.Np
  ηd := c.cd
  Nd := S.Nd
  rs := c.cr
  Ms := S.Ms
  ηR := c.cR
  NR := S.NR

/-- **The combination `Σ_{b ∈ cols} U b · d b`** of columns. -/
def PCol.lin {ι : Type*} (cols : Finset ι) (d : ι → ℝ) (U : ι → PCol P Y) : PCol P Y where
  ca j := ∑ b ∈ cols, (U b).ca j * d b
  co i := ∑ b ∈ cols, (U b).co i * d b
  cp q := ∑ b ∈ cols, (U b).cp q * d b
  cd i := ∑ b ∈ cols, (U b).cd i * d b
  cr x := ∑ b ∈ cols, (U b).cr x * d b
  cR i := ∑ b ∈ cols, (U b).cR i * d b

/-- The size of the partner of an ordinary seed (it reads only the sizes). -/
def PSz.sN (S : PSz P Y) (s : OSeedN P Y.st (lF P Y)) : ℝ :=
  match s.1.2 with
  | .unsel => S.No s.1.1
  | .diag => S.Nd s.1.1
  | .off => S.No s.1.1 + S.Nd s.1.1
  | .res => 0
  | .long => 0

theorem seedN_eq (S : PSz P Y) (c : PCol P Y) (s : OSeedN P Y.st (lF P Y)) :
    (c.bds S).seedN s = S.sN s := by
  obtain ⟨⟨i, k⟩, hs⟩ := s
  cases k <;> rfl

theorem sA_bds (S : PSz P Y) (c : PCol P Y) (n : AIdxN P Y.st (lF P Y)) : (c.bds S).sA n = 0 := by
  rcases n with j | i <;> rfl

variable {ι : Type*} (cols : Finset ι) (d : ι → ℝ) (U : ι → PCol P Y) (S : PSz P Y)

/-- **A word's bound is linear in the seed move and the relative shell moves.** -/
theorem wf_lin {m : ℕ} (ws : Fin m → AccN P Y.st (lF P Y)) (δ : ι → ℝ) (N : ℝ) :
    ((PCol.lin cols d U).bds S).wf ws (∑ b ∈ cols, δ b * d b) N =
      ∑ b ∈ cols, ((U b).bds S).wf ws (δ b) N * d b := by
  simp only [Bds.wf, PCol.bds, PCol.lin]
  have h1 : ∑ i, ∑ b ∈ cols, (U b).cr (ws i) * d b = ∑ b ∈ cols, (∑ i, (U b).cr (ws i)) * d b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
  rw [h1, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem seedB_lin (s : OSeedN P Y.st (lF P Y)) :
    ((PCol.lin cols d U).bds S).seedB s = ∑ b ∈ cols, ((U b).bds S).seedB s * d b := by
  obtain ⟨⟨i, k⟩, hs⟩ := s
  cases k <;> simp [Bds.seedB, PCol.bds, PCol.lin, add_mul, Finset.sum_add_distrib]

theorem bA_lin (n : AIdxN P Y.st (lF P Y)) :
    ((PCol.lin cols d U).bds S).bA n = ∑ b ∈ cols, ((U b).bds S).bA n * d b := by
  rcases n with j | i <;> rfl

theorem bO_lin (n : OIdxN P Y.st (lF P Y)) :
    ((PCol.lin cols d U).bds S).bO n = ∑ b ∈ cols, ((U b).bds S).bO n * d b := by
  rcases n with i | v
  · rfl
  · show |ocoefN P Y.st (lF P Y) v.2.1.1 v.1| *
        ((PCol.lin cols d U).bds S).wf v.2.1.2 (((PCol.lin cols d U).bds S).seedB v.2.1.1)
          (((PCol.lin cols d U).bds S).seedN v.2.1.1) =
      ∑ b ∈ cols, |ocoefN P Y.st (lF P Y) v.2.1.1 v.1| *
        ((U b).bds S).wf v.2.1.2 (((U b).bds S).seedB v.2.1.1) (((U b).bds S).seedN v.2.1.1) * d b
    rw [seedB_lin, seedN_eq, wf_lin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [seedN_eq]; ring

theorem bP_lin (n : PIdxN P Y.st (lF P Y)) :
    ((PCol.lin cols d U).bds S).bP n = ∑ b ∈ cols, ((U b).bds S).bP n * d b := by
  rcases n with ((q | i | w) | v)
  · rfl
  · rfl
  · show |(1 : ℝ) / w.1.factorial| *
        ((PCol.lin cols d U).bds S).wf w.2.1.2 (∑ b ∈ cols, (U b).cp w.2.1.1 * d b) (S.Np w.2.1.1) =
      ∑ b ∈ cols, |(1 : ℝ) / w.1.factorial| * ((U b).bds S).wf w.2.1.2 ((U b).cp w.2.1.1) (S.Np w.2.1.1) * d b
    rw [wf_lin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  · show |(if lF P Y v.2.1.1.1 then (1 : ℝ) / v.1.factorial else 1 / (v.1 + 1).factorial)| *
        ((PCol.lin cols d U).bds S).wf v.2.1.2 (∑ b ∈ cols, (U b).cR v.2.1.1.1 * d b) (S.NR v.2.1.1.1) =
      ∑ b ∈ cols, |(if lF P Y v.2.1.1.1 then (1 : ℝ) / v.1.factorial else 1 / (v.1 + 1).factorial)| *
        ((U b).bds S).wf v.2.1.2 ((U b).cR v.2.1.1.1) (S.NR v.2.1.1.1) * d b
    rw [wf_lin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

/-! ### Nonnegativity of the output coefficients -/

/-- Nonnegative columns and sizes. -/
def PCol.Nonneg (c : PCol P Y) : Prop :=
  (∀ j, 0 ≤ c.ca j) ∧ (∀ i, 0 ≤ c.co i) ∧ (∀ q, 0 ≤ c.cp q) ∧ (∀ i, 0 ≤ c.cd i) ∧ (∀ x, 0 ≤ c.cr x) ∧
    (∀ i, 0 ≤ c.cR i)

def PSz.Nonneg (S : PSz P Y) : Prop :=
  (∀ i, 0 ≤ S.No i) ∧ (∀ q, 0 ≤ S.Np q) ∧ (∀ i, 0 ≤ S.Nd i) ∧ (∀ x, 0 ≤ S.Ms x) ∧ (∀ i, 0 ≤ S.NR i)

variable {cols d U S}

theorem wf_nonneg {c : PCol P Y} (hc : c.Nonneg) (hS : S.Nonneg) {m : ℕ} (ws : Fin m → AccN P Y.st (lF P Y))
    {δ N : ℝ} (hδ : 0 ≤ δ) (hN : 0 ≤ N) : 0 ≤ (c.bds S).wf ws δ N := by
  unfold Bds.wf
  have h1 : 0 ≤ ∏ i, S.Ms (ws i) := Finset.prod_nonneg fun i _ => hS.2.2.2.1 _
  have h2 : 0 ≤ ∑ i, c.cr (ws i) := Finset.sum_nonneg fun i _ => hc.2.2.2.2.1 _
  show 0 ≤ 2 ^ m * (∏ i, S.Ms (ws i)) * (δ + (∑ i, c.cr (ws i)) * N)
  positivity

theorem sN_nonneg (hS : S.Nonneg) (s : OSeedN P Y.st (lF P Y)) : 0 ≤ S.sN s := by
  obtain ⟨⟨i, k⟩, hs⟩ := s
  cases k
  all_goals first
    | exact le_rfl
    | exact hS.1 i
    | exact hS.2.2.1 i
    | exact add_nonneg (hS.1 i) (hS.2.2.1 i)

theorem bA_nonneg {c : PCol P Y} (hc : c.Nonneg) (n : AIdxN P Y.st (lF P Y)) : 0 ≤ (c.bds S).bA n := by
  rcases n with j | i
  · exact hc.1 j
  · exact hc.2.2.2.1 i.1

theorem bO_nonneg {c : PCol P Y} (hc : c.Nonneg) (hS : S.Nonneg) (n : OIdxN P Y.st (lF P Y)) :
    0 ≤ (c.bds S).bO n := by
  rcases n with i | v
  · exact hc.2.1 i.1
  · show 0 ≤ |ocoefN P Y.st (lF P Y) v.2.1.1 v.1| *
        (c.bds S).wf v.2.1.2 ((c.bds S).seedB v.2.1.1) ((c.bds S).seedN v.2.1.1)
    refine mul_nonneg (abs_nonneg _) (wf_nonneg hc hS _ ?_ ?_)
    · obtain ⟨⟨i, k⟩, hs⟩ := v.2.1.1
      cases k
      all_goals first
        | exact le_rfl
        | exact hc.2.1 i
        | exact hc.2.2.2.1 i
        | exact add_nonneg (hc.2.1 i) (hc.2.2.2.1 i)
    · rw [seedN_eq]; exact sN_nonneg hS _

theorem bP_nonneg {c : PCol P Y} (hc : c.Nonneg) (hS : S.Nonneg) (n : PIdxN P Y.st (lF P Y)) :
    0 ≤ (c.bds S).bP n := by
  rcases n with ((q | i | w) | v)
  · exact hc.2.2.1 q
  · exact hc.2.2.2.2.2 i.1
  · exact mul_nonneg (abs_nonneg _) (wf_nonneg hc hS _ (hc.2.2.1 _) (hS.2.1 _))
  · exact mul_nonneg (abs_nonneg _) (wf_nonneg hc hS _ (hc.2.2.2.2.2 _) (hS.2.2.2.2 _))

end Col

/-! ## 2. The pass in column form -/

section Pass
variable {Y Y' : GState L} {P P' : Params} (c : PCtx P P' Y Y') (π : I1WPass.Prim Y.st)
  (π' : I1WPass.Prim Y'.st)

/-- The new atom coefficient of column `b`. -/
def outA {ι : Type*} (U : ι → PCol P Y) (S : PSz P Y) (b : ι)
    (j : (PX.FC.cpassC P Y π (lF P Y)).st.aIdx) : ℝ :=
  ((U b).bds S).bA (atomE P Y (lF P Y) π j)

/-- The new ordinary-record coefficient of column `b`. -/
def outO {ι : Type*} (U : ι → PCol P Y) (S : PSz P Y) (b : ι)
    (i : (PX.FC.cpassC P Y π (lF P Y)).st.ord.idx) : ℝ :=
  ((U b).bds S).bO (ordE P Y (lF P Y) π i)

/-- The new pending-record coefficient of column `b`. -/
def outP {ι : Type*} (U : ι → PCol P Y) (S : PSz P Y) (b : ι)
    (q : (PX.FC.cpassC P Y π (lF P Y)).st.pend.idx) : ℝ :=
  ((U b).bds S).bP (pendE P Y (lF P Y) π q)

/-- **The completed pass in column form, every item kind** ((I1) of `ItemInv` after the pass along
`QUNv.passIsoN`): from `QUNv.Hyp` for the combined bounds `Σ_b U b · d b`. -/
theorem pass_cols {ι : Type*} (cols : Finset ι) (d : ι → ℝ) (U : ι → PCol P Y) (S : PSz P Y)
    (h : Hyp c π π' ((PCol.lin cols d U).bds S)) :
    (∀ j, ‖((PX.FC.cpassC P' Y' π' (lF P' Y')).st.atom (eaU (passIsoN c π π') j)).op -
        ((PX.FC.cpassC P Y π (lF P Y)).st.atom j).op‖ ≤ ∑ b ∈ cols, outA π U S b j * d b) ∧
    (∀ i, ‖((PX.FC.cpassC P' Y' π' (lF P' Y')).st.ord.entry (eoU (passIsoN c π π') i)).op -
        ((PX.FC.cpassC P Y π (lF P Y)).st.ord.entry i).op‖ ≤ ∑ b ∈ cols, outO π U S b i * d b) ∧
    (∀ q : PSub (UL L) (PX.FC.cpassC P Y π (lF P Y)),
      ‖((PX.FC.cpassC P' Y' π' (lF P' Y')).st.pend.entry ((passIsoN c π π').ep q).1).op -
        ((PX.FC.cpassC P Y π (lF P Y)).st.pend.entry q.1).op‖ ≤ ∑ b ∈ cols, outP π U S b q.1 * d b) := by
  have hN := pass_item c π π' h
  refine ⟨fun j => ?_, fun i => ?_, fun q => ?_⟩
  · have h1 := hN.atom ⟨j, Finset.subset_univ _⟩
    rw [sA_bds, sub_zero, bA_lin] at h1
    exact h1
  · have h1 := hN.ord ⟨i, Finset.subset_univ _⟩
    rw [bO_lin] at h1
    exact h1
  · have h1 := hN.pend q
    rw [bP_lin] at h1
    exact h1

end Pass

/-! ## 3. The residual with the localized energy column -/

section Res
variable {Y Y' : GState L} {P P' : Params} (c : PCtx P P' Y Y') (π : I1WPass.Prim Y.st)
  (π' : I1WPass.Prim Y'.st)

/-- **The localized residual bound** of a selected principal `i`: the atoms read are those of `Sg i`. -/
def resLB (B : Bds P Y) (Sg : Y.st.ord.idx → Finset Y.st.aIdx) (NS : Y.st.ord.idx → ℝ)
    (i : Y.st.ord.idx) : ℝ :=
  if lF P Y i then B.ηo i
  else B.ηo i + B.ηd i + 2 * (∑ x ∈ fib P Y i, B.rs x * B.Ms x) * NS i +
    2 * (∑ x ∈ fib P Y i, B.Ms x) * ∑ j ∈ Sg i, B.ηa j

theorem comm_sum_loc (A : Op L) {α : Type*} [Fintype α] (a : α → Op L) (S : Finset α)
    (h : ∀ j ∉ S, PX.comm A (a j) = 0) : PX.comm A (∑ j, a j) = PX.comm A (∑ j ∈ S, a j) := by
  unfold PX.comm at h ⊢
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => h j hj]

/-- **The residual reads only the atoms meeting its shells**: if the capped shell sums of `i` (both sides)
commute with every atom outside `Sg i`, the residual moves by at most the localized bound. -/
theorem res_loc {B : Bds P Y}
    (hord : ∀ i, ‖(Y'.st.ord.entry (eoU c.e i)).op - (Y.st.ord.entry i).op‖ ≤ B.ηo i)
    (hatom : ∀ j, ‖(Y'.st.atom (eaU c.e j)).op - (Y.st.atom j).op‖ ≤ B.ηa j)
    (hsplit : ∀ i, i ∈ shortN P Y.st (lF P Y) → ‖π'.gd (eoU c.e i) - π.gd i‖ ≤ B.ηd i)
    (hs : ∀ x, ‖ah π' (eAccU c x) - ah π x‖ ≤ B.rs x * B.Ms x) (hm : ∀ x, ‖ah π x‖ ≤ B.Ms x)
    (Sg : Y.st.ord.idx → Finset Y.st.aIdx) (NS : Y.st.ord.idx → ℝ)
    (hNS : ∀ i, ‖∑ j ∈ Sg i, (Y'.st.atom (eaU c.e j)).op‖ ≤ NS i)
    (hc : ∀ i, i ∈ shortN P Y.st (lF P Y) → ∀ j ∉ Sg i,
      PX.comm (I1WPass.Aghat P Y.st π i) (Y.st.atom j).op = 0)
    (hc' : ∀ i, i ∈ shortN P Y.st (lF P Y) → ∀ j ∉ Sg i,
      PX.comm (I1WPass.Aghat P' Y'.st π' (eoU c.e i)) (Y'.st.atom (eaU c.e j)).op = 0)
    (i : Y.st.ord.idx) (hi : i ∈ Weak.sel P Y.st) :
    ‖RN P' Y'.st (lF P' Y') π' (eoU c.e i) - RN P Y.st (lF P Y) π i‖ ≤ resLB B Sg NS i := by
  unfold RN resLB
  by_cases hl : lF P Y i
  · rw [QUNear.ite_pos' hl, QUNear.ite_pos' ((lng_eoU c i hi).2 hl), QUNear.ite_pos' hl]
    exact hord i
  · have hl' : ¬ lF P' Y' (eoU c.e i) := fun h' => hl ((lng_eoU c i hi).1 h')
    have hsh : i ∈ shortN P Y.st (lF P Y) := Finset.mem_filter.2 ⟨hi, hl⟩
    rw [QUNear.ite_neg' hl, QUNear.ite_neg' hl', QUNear.ite_neg' hl]
    have hg : ‖I1WPass.goff Y'.st π' (eoU c.e i) - I1WPass.goff Y.st π i‖ ≤ B.ηo i + B.ηd i := by
      have e3 : I1WPass.goff Y'.st π' (eoU c.e i) - I1WPass.goff Y.st π i =
          ((Y'.st.ord.entry (eoU c.e i)).op - (Y.st.ord.entry i).op) -
            (π'.gd (eoU c.e i) - π.gd i) := by
        unfold I1WPass.goff
        abel
      rw [e3]
      exact (norm_sub_le _ _).trans (add_le_add (hord i) (hsplit i hsh))
    -- localize the two commutators
    have hD : Y.st.D = ∑ j, (Y.st.atom j).op := rfl
    have hD' : Y'.st.D = ∑ j, (Y'.st.atom (eaU c.e j)).op :=
      (Fintype.sum_equiv (eaU c.e) (fun j => (Y'.st.atom (eaU c.e j)).op) (fun j' => (Y'.st.atom j').op)
        fun _ => rfl).symm
    have hL : PX.comm (I1WPass.Aghat P Y.st π i) Y.st.D =
        PX.comm (I1WPass.Aghat P Y.st π i) (∑ j ∈ Sg i, (Y.st.atom j).op) := by
      rw [hD]; exact comm_sum_loc _ _ _ (hc i hsh)
    have hL' : PX.comm (I1WPass.Aghat P' Y'.st π' (eoU c.e i)) Y'.st.D =
        PX.comm (I1WPass.Aghat P' Y'.st π' (eoU c.e i)) (∑ j ∈ Sg i, (Y'.st.atom (eaU c.e j)).op) := by
      rw [hD']; exact comm_sum_loc _ _ _ (hc' i hsh)
    rw [hL, hL']
    have hA := Aghat_near c π π' hs i hsh
    have hN := Aghat_norm π hm i hsh
    have h0 : 0 ≤ ∑ x ∈ fib P Y i, B.rs x * B.Ms x := (norm_nonneg _).trans hA
    have hdS : ‖∑ j ∈ Sg i, (Y'.st.atom (eaU c.e j)).op - ∑ j ∈ Sg i, (Y.st.atom j).op‖ ≤
        ∑ j ∈ Sg i, B.ηa j := by
      rw [← Finset.sum_sub_distrib]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hatom j)
    have h1 : 2 * ‖I1WPass.Aghat P' Y'.st π' (eoU c.e i) - I1WPass.Aghat P Y.st π i‖ *
        ‖∑ j ∈ Sg i, (Y'.st.atom (eaU c.e j)).op‖ ≤ 2 * (∑ x ∈ fib P Y i, B.rs x * B.Ms x) * NS i :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA zero_le_two) (hNS i) (norm_nonneg _)
        (mul_nonneg zero_le_two h0)
    have h2 : 2 * ‖I1WPass.Aghat P Y.st π i‖ *
        ‖∑ j ∈ Sg i, (Y'.st.atom (eaU c.e j)).op - ∑ j ∈ Sg i, (Y.st.atom j).op‖ ≤
        2 * (∑ x ∈ fib P Y i, B.Ms x) * ∑ j ∈ Sg i, B.ηa j :=
      mul_le_mul (mul_le_mul_of_nonneg_left hN zero_le_two) hdS (norm_nonneg _)
        (mul_nonneg zero_le_two ((norm_nonneg _).trans hN))
    refine (norm_res_sub_le (I1WPass.goff Y.st π i) (I1WPass.goff Y'.st π' (eoU c.e i))
      (I1WPass.Aghat P Y.st π i) (I1WPass.Aghat P' Y'.st π' (eoU c.e i))
      (∑ j ∈ Sg i, (Y.st.atom j).op) (∑ j ∈ Sg i, (Y'.st.atom (eaU c.e j)).op)).trans ?_
    linarith

end Res

/-- **The localized residual bound is linear in the inputs** (sizes fixed): the residual column of the
combination is the combination of the per-column residual bounds. -/
theorem resLB_lin {P : Params} {Y : GState L} {ι : Type*} (cols : Finset ι) (d : ι → ℝ)
    (U : ι → PCol P Y) (S : PSz P Y) (Sg : Y.st.ord.idx → Finset Y.st.aIdx) (NS : Y.st.ord.idx → ℝ)
    (i : Y.st.ord.idx) :
    resLB ((PCol.lin cols d U).bds S) Sg NS i = ∑ b ∈ cols, resLB ((U b).bds S) Sg NS i * d b := by
  unfold resLB
  by_cases hl : lF P Y i
  · simp only [hl, ↓reduceIte]; rfl
  · simp only [hl, ↓reduceIte, PCol.bds, PCol.lin]
    have e1 : ∑ x ∈ fib P Y i, (∑ b ∈ cols, (U b).cr x * d b) * S.Ms x =
        ∑ b ∈ cols, (∑ x ∈ fib P Y i, (U b).cr x * S.Ms x) * d b := by
      have e0 : ∑ x ∈ fib P Y i, (∑ b ∈ cols, (U b).cr x * d b) * S.Ms x =
          ∑ x ∈ fib P Y i, ∑ b ∈ cols, (U b).cr x * S.Ms x * d b :=
        Finset.sum_congr rfl fun x _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [e0, Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
    have e2 : ∑ j ∈ Sg i, ∑ b ∈ cols, (U b).ca j * d b = ∑ b ∈ cols, (∑ j ∈ Sg i, (U b).ca j) * d b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
    rw [e1, e2]
    have e3 : ∀ b, ((U b).co i + (U b).cd i + 2 * (∑ x ∈ fib P Y i, (U b).cr x * S.Ms x) * NS i +
        2 * (∑ x ∈ fib P Y i, S.Ms x) * ∑ j ∈ Sg i, (U b).ca j) * d b =
        (U b).co i * d b + (U b).cd i * d b +
          (2 * NS i) * ((∑ x ∈ fib P Y i, (U b).cr x * S.Ms x) * d b) +
          (2 * ∑ x ∈ fib P Y i, S.Ms x) * ((∑ j ∈ Sg i, (U b).ca j) * d b) := fun b => by ring
    simp only [e3, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

end QPS2
