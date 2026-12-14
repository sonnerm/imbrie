import imbrie.QPBXTCCertY
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QUCovWeight
import imbrie.QPBXTCSel
import imbrie.QPBXTCCertP
import imbrie.QUY2Erase

/-! # QPBXTCCertYC · the selection rule of Y-TRI and its Y certificate (`YCertR`)

Round of 2026-12-08, package Y-TRI, open hypothesis `QPBXTCCertY.YCertR`. Log: `QP_CERTYC_log.md`.

**§0 Satisfiability (proved).** `YCertR` as typed is satisfiable and asks for nothing impossible: the
keep-all selection has a certificate at every term (`yCertR_keepAll`, from `QPBXTCSel.ycert_allKept`).
So `YCertR` alone is free; its content is the coupling with `YSlotsR` at the SAME selection (the fewer
rows a selection keeps, the easier `YSlotsR`). No correction of the statement is needed.

**§1 Ply certificates (proved).** `plyComap` (transport along a cost-preserving injection),
`plyOneAnchor` (one anchor, cap `X ≤ B n`: copies of grade `≤ X`, at most `P₀` per dyadic bin),
`plyPerCopy` (one anchor per copy: total grade `≤ B n`).

**§2 Abstract assembly (proved).** `ycert_of_classes`: a list of copies tagged by nodes, a class per
node, and the seven per-class clauses (outer: `≤ 3` copies of grade `≤ n`; small: grade `≤ n₀`; four
ply certificates; short: total `≤ B_sh n`) give a `YCert`.

**§3 The rule (defined).** A classification `cls` (the paper's geometric classes, CP2-B §§4–9; an input)
is made effective (`effC`): grade `0` is never erased (`nh_pos`), grade in `[1, n₀]` is `small`
(whatever `cls` says), a node of grade `> n₀` keeps the class `cls` gives it unless that class is `small`.
Every class `d` comes with its budget clause `Guard d` (exact constants of `YCert` at `k`) on the term's
copies of class `d`; `selY k cls` erases a node iff its class's guard holds at the term.
**`yCertR_selY`**: `YCertR F γ cut k (selY F γ k cls)` for EVERY family, cut, `k` (nonnegative ply
budgets) and classification — unconditionally (§4). The budget clauses do not enter `YCertR`; they
decide WHICH rows `selY` erases (`selY_false_iff`, `selY_eq_true_of_budgets`), i.e. they are what
`YSlotsR` at `selY` consumes.

**§5 Budgets, frozen per class** at `F3`/`cutYO`/`kT` (`BudR`, with the exact constants in `Guard`):
outer (`≤ 3` copies; the cost half is proved: `guardOuter_cost_F3`), zspan `B = 4C_ch q₀`, preb
`B = 2C_AC_G`, thin `B = 8C_θ`, `P_*` `B = 1` (each a `PlyCert` with `P₀ = 270`, i.e. `4P₀B n` of
grade), short `B_sh = 1246.2`; small is proved (`budSmall`).

**§6 Closed instances.** `clsRoot` (outer = the term's top shell node, nothing else), `selYR := selY kT
clsRoot` (erases the top shell node if it has `≤ 3` copies, and all small nodes) and `selY0 := selY kT
clsNone` (erases exactly the nodes of grade `1..144`: `selY0_false_iff`); `budR_clsNone` (every budget
clause holds for the empty classification: they are consistent, and cheap on their own). Consumer: `yTri_F3_selY`,
`selCertField_selY` (the field `sel_cert` with `YCertR` discharged).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop

namespace QPBXTCCertYC

open CLEx QUCovWeight QPBXTCSel QPBXTCCertP QPBXTCCertY QUY2Erase

/-! ## 0. `YCertR` is satisfiable (keep-all) -/

section Sat
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ)

/-- The keep-all selection rule. -/
def selAll : SelRule F γ := fun _ _ _ _ _ _ _ => true

/-- **`YCertR` holds at keep-all** (at `kT`): it never asks for a certificate where none exists. -/
theorem yCertR_keepAll : YCertR F γ cut QPBXY.kT (selAll F γ) := by
  intro L ω j i t _ τ _ _
  exact ycert_allKept _ (kept_copiesOf_true _ _ _) _

end Sat

/-! ## 1. Ply certificates -/

section Ply

/-- **Transport of a ply certificate** along an injection that preserves the costs. -/
def plyComap {ι ι' : Type} {S : Finset ι} {c : ι → ℕ} {P0 : ℕ} {B n : ℝ}
    (Y : PlyCert S c P0 B n) (S' : Finset ι') (c' : ι' → ℕ) (e : ι' → ι)
    (he : Function.Injective e) (hS : ∀ i ∈ S', e i ∈ S) (hc : ∀ i ∈ S', c' i = c (e i)) :
    PlyCert S' c' P0 B n where
  α := Y.α
  A := Y.A
  anc := fun i => Y.anc (e i)
  X := Y.X
  mem := fun i hi => Y.mem _ (hS i hi)
  cap := fun i hi => by rw [hc i hi]; exact Y.cap _ (hS i hi)
  X_nonneg := Y.X_nonneg
  ply := fun a ha k => by
    refine le_trans ?_ (Y.ply a ha k)
    refine Finset.card_le_card_of_injOn e ?_ (fun x _ y _ h => he h)
    intro x hx
    simp only [Finset.coe_filter] at hx ⊢
    obtain ⟨h1, h2, h3⟩ := hx
    exact ⟨hS x h1, h2, by rw [← hc x h1]; exact h3⟩
  budget := Y.budget

/-- **One anchor** (the `P_*` shape): copies of grade in `[1, X]`, at most `P₀` per dyadic bin,
`0 ≤ X ≤ B n`. Such a set has total grade up to `4 P₀ X`. -/
def plyOneAnchor {ι : Type} (S : Finset ι) (c : ι → ℕ) (P0 : ℕ) (B n X : ℝ) (hX0 : 0 ≤ X)
    (hXB : X ≤ B * n) (hcap : ∀ i ∈ S, (c i : ℝ) ≤ X)
    (hply : ∀ k : ℕ, (S.filter fun i => Nat.log 2 (c i) = k).card ≤ P0) : PlyCert S c P0 B n where
  α := Unit
  A := {()}
  anc := fun _ => ()
  X := fun _ => X
  mem := fun _ _ => Finset.mem_singleton_self _
  cap := hcap
  X_nonneg := fun _ _ => hX0
  ply := fun _ _ k => by simpa using hply k
  budget := by simpa using hXB

/-- **One anchor per copy** (`P₀ ≥ 1`): total grade `≤ B n`. -/
def plyPerCopy {ι : Type} (S : Finset ι) (c : ι → ℕ) (P0 : ℕ) (B n : ℝ) (hP : 1 ≤ P0)
    (hsum : ∑ i ∈ S, (c i : ℝ) ≤ B * n) : PlyCert S c P0 B n where
  α := ι
  A := S
  anc := id
  X := fun i => c i
  mem := fun _ hi => hi
  cap := fun _ _ => le_rfl
  X_nonneg := fun _ _ => Nat.cast_nonneg _
  ply := fun a _ k => by
    refine le_trans (Finset.card_le_one.mpr fun x hx y hy => ?_) hP
    simp only [Finset.mem_filter, id] at hx hy
    exact hx.2.1.trans hy.2.1.symm
  budget := hsum

end Ply

/-! ## 2. The abstract assembly: a Y certificate from per-class clauses -/

section Abstract
variable {α : Type} (tl : List α) (f : α → Copy) (cl : α → Option Del)

/-- The erased copies of class `d`, as indices of the tagged list. -/
def ers (d : Del) : Finset (Fin tl.length) :=
  Finset.univ.filter fun i => (f (tl.get i)).kept = false ∧ cl (tl.get i) = some d

theorem len_map : (tl.map f).length = tl.length := List.length_map _

/-- The index cast from the copies to the tagged list. -/
def ix (i : Fin (tl.map f).length) : Fin tl.length := Fin.cast (len_map tl f) i

theorem ix_inj : Function.Injective (ix tl f) := fun a b h => by
  unfold ix at h; exact Fin.cast_injective _ h

theorem get_map_ix (i : Fin (tl.map f).length) : (tl.map f).get i = f (tl.get (ix tl f i)) := by
  simp [ix, List.get_eq_getElem]

/-- The deletion-set map: the class of the node (`outer` on unclassified, kept, copies). -/
def delC (i : Fin (tl.map f).length) : Del := (cl (tl.get (ix tl f i))).getD .outer

variable {tl f cl}

theorem mem_delSet_iff (hk : ∀ a ∈ tl, (f a).kept = false → (cl a).isSome) (d : Del)
    (i : Fin (tl.map f).length) :
    i ∈ delSet (tl.map f) (delC tl f cl) d ↔ ix tl f i ∈ ers tl f cl d := by
  simp only [delSet, erIdx, ers, Finset.mem_filter, Finset.mem_univ, true_and, get_map_ix, delC]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hs := hk _ (List.get_mem _ _) h1
    rcases hc : cl (tl.get (ix tl f i)) with _ | d'
    · rw [hc] at hs; simp at hs
    · rw [hc] at h2; simp at h2; rw [h2]
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]; rfl⟩

theorem nh_get (i : Fin (tl.map f).length) : ((tl.map f).get i).nh = (f (tl.get (ix tl f i))).nh := by
  rw [get_map_ix]

/-- **The Y certificate from the seven per-class clauses** (CP2-B §9's sum, per class): erased copies
are classified, have grade `≥ 1`; small copies grade `≤ n₀`; outer: `≤ 3` copies of grade `≤ n`; ply
certificates for zspan / preb / thin / `P_*` with the budgets of `YCert`; short: total `≤ B_sh n`. -/
theorem ycert_of_classes {n : ℕ} {k : YConsts}
    (hk : ∀ a ∈ tl, (f a).kept = false → (cl a).isSome)
    (hpos : ∀ a ∈ tl, (f a).kept = false → 1 ≤ (f a).nh)
    (hsmall : ∀ a ∈ tl, (f a).kept = false → cl a = some .small → (f a).nh ≤ k.n0)
    (houter : (ers tl f cl .outer).card ≤ 3)
    (houterc : ∀ a ∈ tl, (f a).kept = false → cl a = some .outer → (f a).nh ≤ n)
    (hz : Nonempty (PlyCert (ers tl f cl .zspan) (fun i => (f (tl.get i)).nh) k.P0 (4 * k.Cch * k.q0) n))
    (hp : Nonempty (PlyCert (ers tl f cl .preb) (fun i => (f (tl.get i)).nh) k.P0 (2 * k.CA * k.CG) n))
    (ht : Nonempty (PlyCert (ers tl f cl .thin) (fun i => (f (tl.get i)).nh) k.P0 (8 * k.Cθ) n))
    (hs : Nonempty (PlyCert (ers tl f cl .pstar) (fun i => (f (tl.get i)).nh) k.P0 1 n))
    (hsh : ∑ i ∈ ers tl f cl .short, ((f (tl.get i)).nh : ℝ) ≤ k.Bsh * n) :
    Nonempty (YCert (tl.map f) n k) := by
  have hm := mem_delSet_iff hk
  have tr : ∀ {B : ℝ} (d : Del),
      Nonempty (PlyCert (ers tl f cl d) (fun i => (f (tl.get i)).nh) k.P0 B n) →
        PlyCert (delSet (tl.map f) (delC tl f cl) d) (fun i => ((tl.map f).get i).nh) k.P0 B n :=
    fun d hY => plyComap (Classical.choice hY) _ _ (ix tl f) (ix_inj tl f)
      (fun i hi => (hm d i).mp hi) (fun i _ => nh_get i)
  have himg : ∀ d, (delSet (tl.map f) (delC tl f cl) d).map ⟨ix tl f, ix_inj tl f⟩ = ers tl f cl d := by
    intro d
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact (hm d i).mp hi
    · intro hx
      refine ⟨Fin.cast (len_map tl f).symm x, (hm d _).mpr ?_, ?_⟩ <;> simp [ix, hx]
  refine ⟨{
    del := delC tl f cl
    nh_pos := fun i hi => ?_
    outer_card := ?_
    outer_cost := fun i hi => ?_
    small_cost := fun i hi => ?_
    zspan := tr _ hz
    preb := tr _ hp
    thin := tr _ ht
    pstar := tr _ hs
    short := ?_ }⟩
  · simp only [erIdx, Finset.mem_filter, Finset.mem_univ, true_and, get_map_ix] at hi
    rw [get_map_ix]; exact hpos _ (List.get_mem _ _) hi
  · rw [← Finset.card_map ⟨ix tl f, ix_inj tl f⟩, himg]; exact houter
  · have h := (hm _ i).mp hi
    simp only [ers, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rw [get_map_ix]; exact houterc _ (List.get_mem _ _) h.1 h.2
  · have h := (hm _ i).mp hi
    simp only [ers, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rw [get_map_ix]; exact hsmall _ (List.get_mem _ _) h.1 h.2
  · have e1 : ∑ i ∈ delSet (tl.map f) (delC tl f cl) .short, (((tl.map f).get i).nh : ℝ) =
        ∑ i ∈ ers tl f cl .short, ((f (tl.get i)).nh : ℝ) := by
      rw [← himg, Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ => by rw [nh_get]; rfl
    rw [e1]; exact hsh

end Abstract

/-! ## 3. The selection rule -/

section Rule
variable {L : ℕ}

/-- The rows of a term tagged by their node (the copies are their image, `copiesOf_eq`). -/
def tagged (plusAt : ℕ → Config L) (val : KRow → ℝ) (τ : LEx L) : List (SInfo L × KRow) :=
  (shellRows plusAt val τ).flatMap fun p => p.2.map fun h => (p.1, h)

/-- The copy of a tagged row under a selection. -/
def mkC (val : KRow → ℝ) (keep : SInfo L → Bool) (x : SInfo L × KRow) : Copy :=
  ⟨val x.2, x.1.δ, x.1.grade, keep x.1⟩

theorem copiesOf_eq (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → Bool) (τ : LEx L) :
    copiesOf plusAt val keep τ = (tagged plusAt val τ).map (mkC val keep) := by
  unfold copiesOf nodeCopies tagged
  rw [List.map_flatMap]
  refine congrArg (fun g => List.flatMap g _) (funext fun p => ?_)
  rw [List.map_map]; rfl

/-- **The effective class of a node**: grade `0` is never erased (`YCert.nh_pos`); grade in `[1, n₀]`
is `small`; above `n₀` the classification's class, except that `small` is dropped there. -/
def effC (k : YConsts) (c : Option Del) (σ : SInfo L) : Option Del :=
  if σ.grade = 0 then none else if σ.grade ≤ k.n0 then some .small else
    if c = some .small then none else c

variable (k : YConsts) (n : ℕ) (tl : List (SInfo L × KRow)) (e : SInfo L → Option Del)

/-- The copies of a term whose node has class `d`. -/
def clsSet (d : Del) : Finset (Fin tl.length) :=
  Finset.univ.filter fun i => e (tl.get i).1 = some d

/-- The grade of a tagged copy. -/
def gr (i : Fin tl.length) : ℕ := (tl.get i).1.grade

/-- **The budget clause of each class** at a term (the exact field of `YCert` at `k`, `n`):
outer `≤ 3` copies of grade `≤ n`; small none (per copy, built into `effC`); zspan, preb, thin, `P_*`:
a ply certificate with budgets `4C_ch q₀`, `2C_AC_G`, `8C_θ`, `1` (cost-bin ply `P₀`); short: total grade
`≤ B_sh n`. -/
def Guard : Del → Prop
  | .outer => (clsSet tl e .outer).card ≤ 3 ∧ ∀ i ∈ clsSet tl e .outer, gr tl i ≤ n
  | .small => True
  | .zspan => Nonempty (PlyCert (clsSet tl e .zspan) (gr tl) k.P0 (4 * k.Cch * k.q0) n)
  | .preb => Nonempty (PlyCert (clsSet tl e .preb) (gr tl) k.P0 (2 * k.CA * k.CG) n)
  | .thin => Nonempty (PlyCert (clsSet tl e .thin) (gr tl) k.P0 (8 * k.Cθ) n)
  | .pstar => Nonempty (PlyCert (clsSet tl e .pstar) (gr tl) k.P0 1 n)
  | .short => ∑ i ∈ clsSet tl e .short, (gr tl i : ℝ) ≤ k.Bsh * n

/-- **The guarded selection at a term**: erase a node iff it has a class whose budget clause holds. -/
def keepG (σ : SInfo L) : Bool := !decide (∃ d, e σ = some d ∧ Guard k n tl e d)

theorem keepG_false_iff (σ : SInfo L) : keepG k n tl e σ = false ↔ ∃ d, e σ = some d ∧ Guard k n tl e d := by
  simp [keepG]

theorem ers_keepG (val : KRow → ℝ) (d : Del) :
    ers tl (mkC val (keepG k n tl e)) (fun x => e x.1) d =
      if Guard k n tl e d then clsSet tl e d else ∅ := by
  ext i
  simp only [ers, clsSet, mkC, Finset.mem_filter, Finset.mem_univ, true_and, keepG_false_iff]
  split_ifs with hg
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨⟨d, h, hg⟩, h⟩
  · simp only [Finset.notMem_empty, iff_false, not_and]
    rintro ⟨d', h1, h2⟩ h3
    rw [h1, Option.some.injEq] at h3
    exact hg (h3 ▸ h2)

/-- **The Y certificate of the guarded selection** (unconditional): for every tagged list, every
classification that never classifies grade-`0` nodes and only classifies nodes of grade `≤ n₀` as small. -/
theorem ycert_keepG (val : KRow → ℝ)
    (hB : 0 ≤ 4 * k.Cch * k.q0 ∧ 0 ≤ 2 * k.CA * k.CG ∧ 0 ≤ 8 * k.Cθ ∧ 0 ≤ k.Bsh)
    (hpos : ∀ σ d, e σ = some d → 1 ≤ σ.grade) (hsm : ∀ σ, e σ = some .small → σ.grade ≤ k.n0) :
    Nonempty (YCert (tl.map (mkC val (keepG k n tl e))) n k) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hE := ers_keepG k n tl e val
  have hply : ∀ (d : Del) (B : ℝ), 0 ≤ B → (Guard k n tl e d →
      Nonempty (PlyCert (clsSet tl e d) (gr tl) k.P0 B n)) →
      Nonempty (PlyCert (ers tl (mkC val (keepG k n tl e)) (fun x => e x.1) d)
        (fun i => (mkC val (keepG k n tl e) (tl.get i)).nh) k.P0 B n) := by
    intro d B hB0 hG
    rw [hE d]
    split_ifs with hg
    · obtain ⟨Y⟩ := hG hg
      exact ⟨plyComap Y _ _ id Function.injective_id (fun i hi => hi) (fun i _ => rfl)⟩
    · exact ⟨plyEmpty _ _ _ _ _ rfl (mul_nonneg hB0 hn)⟩
  refine ycert_of_classes (cl := fun x => e x.1) ?_ ?_ ?_ ?_ ?_
    (hply .zspan _ hB.1 id) (hply .preb _ hB.2.1 id) (hply .thin _ hB.2.2.1 id)
    (hply .pstar _ zero_le_one id) ?_
  · intro a _ h
    obtain ⟨d, h1, -⟩ := (keepG_false_iff k n tl e a.1).mp h
    simp [h1]
  · intro a _ h
    obtain ⟨d, h1, -⟩ := (keepG_false_iff k n tl e a.1).mp h
    exact hpos _ _ h1
  · intro a _ _ h; exact hsm _ h
  · rw [hE]
    split_ifs with hg
    · exact hg.1
    · simp
  · intro a ha h1 h2
    obtain ⟨d, h3, hg⟩ := (keepG_false_iff k n tl e a.1).mp h1
    rw [h2, Option.some.injEq] at h3
    subst h3
    obtain ⟨i, hi⟩ := List.get_of_mem ha
    have := hg.2 i (by simp only [clsSet, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hi]; exact h2)
    unfold gr at this; rw [hi] at this
    exact this
  · rw [hE]
    split_ifs with hg
    · exact hg
    · simpa using mul_nonneg hB.2.2.2 hn

end Rule

/-! ## 4. The selection rule of a family and `YCertR` -/

section Family
variable (F : RuleFam) (γ : ℝ)

/-- **A classification of the nodes of a term** (CP2-B §§4–9, the plan's B3; input): per capped shell
and term, the deletion set a node belongs to (or none). On paper: outer = the root shell's node; zspan
(55) = the node's projected hull is a point; preb (57) = a cell of its window is born after its clock;
thin (56) = `|πJ| < σ.grade/12`; `P_*` = its window contains the cell `P_*` of the largest selected core;
short (8.4) = cost `≤ T₀ M_U^{p'}` at an endpoint component. Small is decided by the grade (`effC`). -/
abbrev YClassR : Type :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), CLEx L → SInfo L → Option Del

variable {F γ}

/-- The tagged rows of a term at a family. -/
abbrev tagF {L : ℕ} (ω : Disorder) (τ : CLEx L) : List (SInfo L × KRow) :=
  tagged (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ)

/-- The effective classification at a shell and term. -/
abbrev effF (k : YConsts) (cls : YClassR F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (τ : CLEx L) : SInfo L → Option Del :=
  fun σ => effC k (cls L ω j i t τ σ) σ

variable (F γ)

/-- **The selection rule `selY k cls`** (a `SelRule`: it reads the shell, the term and the node): a node
is erased iff its effective class (`effC`: grade `0` never, grade `1..n₀` small, else `cls`) has its budget
clause (`Guard`, the exact `YCert` constants at `k`) at that term. -/
def selY (k : YConsts) (cls : YClassR F γ) : SelRule F γ :=
  fun L ω j i t τ => keepG k (grade F γ ω L j i) (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ)

theorem effC_pos (k : YConsts) {L : ℕ} (c : Option Del) (σ : SInfo L) (d : Del) (h : effC k c σ = some d) :
    1 ≤ σ.grade := by
  unfold effC at h
  split_ifs at h with h0 <;> omega

theorem effC_small (k : YConsts) {L : ℕ} (c : Option Del) (σ : SInfo L) (h : effC k c σ = some .small) :
    σ.grade ≤ k.n0 := by
  unfold effC at h
  split_ifs at h with h0 h1 h2
  · exact h1
  · exact absurd h h2

/-- **`YCertR` for the selection rule `selY k cls`** (proved, unconditional): every family, cut,
`k` with nonnegative ply budgets and `B_sh`, every classification. -/
theorem yCertR_selY (cut : CutFam F γ) (k : YConsts)
    (hB : 0 ≤ 4 * k.Cch * k.q0 ∧ 0 ≤ 2 * k.CA * k.CG ∧ 0 ≤ 8 * k.Cθ ∧ 0 ≤ k.Bsh) (cls : YClassR F γ) :
    YCertR F γ cut k (selY F γ k cls) := by
  intro L ω j i t _ τ _ _
  rw [copiesOf_eq]
  exact ycert_keepG k _ _ _ _ hB (fun σ d h => effC_pos k _ σ d h) (fun σ h => effC_small k _ σ h)

theorem kT_budgets_nonneg :
    0 ≤ 4 * QPBXY.kT.Cch * QPBXY.kT.q0 ∧ 0 ≤ 2 * QPBXY.kT.CA * QPBXY.kT.CG ∧ 0 ≤ 8 * QPBXY.kT.Cθ ∧
      0 ≤ QPBXY.kT.Bsh := by
  norm_num [QPBXY.kT]

/-- **The assembly at `F3`, `cutYO`, `kT`** (the instance `yTri_F3` consumes). -/
theorem yCertR_selY_F3 (P : DisorderLaw) (γ : ℝ) (cls : YClassR (QXFinal3.F3 P QUConst.qStar) γ) :
    YCertR (QXFinal3.F3 P QUConst.qStar) γ (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      QPBXY.kT (selY (QXFinal3.F3 P QUConst.qStar) γ QPBXY.kT cls) :=
  yCertR_selY _ γ _ QPBXY.kT kT_budgets_nonneg cls

/-! ### What `selY` erases -/

/-- **`selY` erases a node iff its effective class has its budget clause at the term.** -/
theorem selY_false_iff (k : YConsts) (cls : YClassR F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (τ : CLEx L) (σ : SInfo L) :
    selY F γ k cls L ω j i t τ σ = false ↔
      ∃ d, effF (i := i) (t := t) k cls τ σ = some d ∧
        Guard k (grade F γ ω L j i) (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ) d :=
  keepG_false_iff _ _ _ _ σ

/-- **Under the budget clauses of all classes at a term, `selY` keeps exactly the unclassified nodes**
(grade `0`, or grade `> n₀` with no class / class `small` from `cls`). -/
theorem selY_eq_true_of_budgets (k : YConsts) (cls : YClassR F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (τ : CLEx L)
    (hG : ∀ d, Guard k (grade F γ ω L j i) (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ) d)
    (σ : SInfo L) :
    selY F γ k cls L ω j i t τ σ = true ↔ effF (i := i) (t := t) k cls τ σ = none := by
  have h := selY_false_iff F γ k cls (ω := ω) (j := j) (i := i) (t := t) τ σ
  rcases he : effF (i := i) (t := t) k cls τ σ with _ | d
  · simp only [he, reduceCtorEq, false_and, exists_false, iff_false] at h
    simp [h]
  · simp only [he, Option.some.injEq, exists_eq_left'] at h
    simp only [reduceCtorEq, iff_false, Bool.not_eq_true]
    exact h.mpr (hG d)

/-- Small nodes (grade `1..n₀`) are always erased: the small clause has no budget. -/
theorem selY_small (k : YConsts) (cls : YClassR F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (τ : CLEx L) (σ : SInfo L)
    (h1 : 1 ≤ σ.grade) (h2 : σ.grade ≤ k.n0) : selY F γ k cls L ω j i t τ σ = false := by
  rw [selY_false_iff]
  refine ⟨.small, ?_, trivial⟩
  show effC k _ σ = _
  unfold effC
  simp [show σ.grade ≠ 0 by omega, h2]

/-- Nodes of grade `0` are always kept. -/
theorem selY_zero (k : YConsts) (cls : YClassR F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (τ : CLEx L) (σ : SInfo L)
    (h0 : σ.grade = 0) : selY F γ k cls L ω j i t τ σ = true := by
  by_contra h
  rw [Bool.not_eq_true, selY_false_iff] at h
  obtain ⟨d, hd, -⟩ := h
  have := effC_pos k _ σ d hd
  omega

end Family

/-! ## 5. The per-class budget clauses (frozen) -/

section Budgets
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (k : YConsts) (cls : YClassR F γ)

/-- **The budget clause of class `d`** at every surviving term of every capped shell. With it, `selY`
erases every node of class `d` (`selY_false_iff`). Constants: those of `Guard` at `k`. -/
def BudR (d : Del) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        Guard k (grade F γ ω L j i) (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ) d

/-- outer (§1, §9): at most `3` copies of grade `≤ n` (coefficient `3`). -/
abbrev BudOuterR : Prop := BudR F γ cut k cls .outer
/-- zero span (55), (5.2): `PlyCert` with `B = 4 C_ch q₀` (`16 P₀ C_ch q₀ = 886.7` at `kT`). -/
abbrev BudZspanR : Prop := BudR F γ cut k cls .zspan
/-- prebirth (57), (6.1): `PlyCert` with `B = 2 C_A C_G` (`8 P₀ C_A C_G = 4955.3` at `kT`). -/
abbrev BudPrebR : Prop := BudR F γ cut k cls .preb
/-- thin (56), (7.1): `PlyCert` with `B = 8 C_θ` (`32 P₀ C_θ = 25920` at `kT`). -/
abbrev BudThinR : Prop := BudR F γ cut k cls .thin
/-- `P_*` (§9): `PlyCert` with `B = 1` (`4 P₀ = 1080` at `kT`). -/
abbrev BudPstarR : Prop := BudR F γ cut k cls .pstar
/-- short endpoints (8.4)–(8.5): total `≤ B_sh n` (`1246.2` at `kT`). -/
abbrev BudShortR : Prop := BudR F γ cut k cls .short

/-- **Small (proved)**: no budget clause. -/
theorem budSmall : BudR F γ cut k cls .small := fun _ _ _ _ _ _ _ _ _ => trivial

/-- **All budgets ⇒ `selY` keeps exactly the unclassified nodes** at every surviving term of every
capped shell (the form `YSlotsR` at `selY` consumes). -/
theorem selY_keep_iff (hO : BudOuterR F γ cut k cls) (hZ : BudZspanR F γ cut k cls)
    (hP : BudPrebR F γ cut k cls) (hT : BudThinR F γ cut k cls) (hS : BudPstarR F γ cut k cls)
    (hSh : BudShortR F γ cut k cls) {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltYCx F γ cut L ω j i t) (hne : lEvalC τ ≠ 0) (σ : SInfo L) :
    selY F γ k cls L ω j i t τ σ = true ↔ effF (i := i) (t := t) k cls τ σ = none := by
  refine selY_eq_true_of_budgets F γ k cls τ (fun d => ?_) σ
  cases d
  · exact hO L ω j i t hf τ hτ hne
  · trivial
  · exact hZ L ω j i t hf τ hτ hne
  · exact hP L ω j i t hf τ hτ hne
  · exact hT L ω j i t hf τ hτ hne
  · exact hS L ω j i t hf τ hτ hne
  · exact hSh L ω j i t hf τ hτ hne

end Budgets

/-! ### The outer cost half at `F3` (proved): every node of a surviving term has grade `≤ n` -/

section OuterF3
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

theorem mem_tagged {L : ℕ} {plusAt : ℕ → Config L} {val : KRow → ℝ} {τ : LEx L}
    {x : SInfo L × KRow} (hx : x ∈ tagged plusAt val τ) :
    ∃ p ∈ shellRows plusAt val τ, p.1 = x.1 := by
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨h, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨p, hp, rfl⟩

/-- **Outer, cost half (proved at `F3`)**: at a capped shell, every copy of a surviving term (any
cut) has grade `≤ n` (`QUNCWin.grade_tags`). So `BudOuterR` reduces to the count `≤ 3`. -/
theorem guardOuter_cost_F3 (cut : CutFam (QXFinal3.F3 P q) γ) (k : YConsts)
    (cls : YClassR (QXFinal3.F3 P q) γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltYCx (QXFinal3.F3 P q) γ cut L ω j i t)
    (hcard : (clsSet (tagF (F := QXFinal3.F3 P q) (γ := γ) ω τ)
      (effF (i := i) (t := t) k cls τ) .outer).card ≤ 3) :
    Guard k (grade (QXFinal3.F3 P q) γ ω L j i) (tagF (F := QXFinal3.F3 P q) (γ := γ) ω τ)
      (effF (i := i) (t := t) k cls τ) .outer := by
  refine ⟨hcard, fun x _ => ?_⟩
  obtain ⟨p, hp, he⟩ := mem_tagged (List.get_mem _ x)
  have := QUNCWin.grade_tags hf (cut L ω j i t) _ _ τ hτ p hp
  unfold gr; rw [← he]; exact this

end OuterF3

/-! ## 6. Closed instances and the consumer -/

section Closed
variable (F : RuleFam) (γ : ℝ)

/-- The empty classification (only the grade decides: small). -/
def clsNone : YClassR F γ := fun _ _ _ _ _ _ _ => none

/-- The top shell node of a labeled term (the root shell of `texShellAtC`'s labelings). -/
def topInfo {L : ℕ} : LEx L → Option (SInfo L)
  | .un (.shell σ _ _ _ _) _ _ _ _ => some σ
  | _ => none

/-- **The root classification** (the plan's outer class, CP2-B §1/§9): the top shell node is `outer`. -/
def clsRoot : YClassR F γ := fun _ _ _ _ _ τ σ => if topInfo (toL τ) = some σ then some .outer else none

/-- **`selY0`**: erases exactly the nodes of grade `1..144`. -/
def selY0 : SelRule F γ := selY F γ QPBXY.kT (clsNone F γ)

/-- **`selYR`**: erases the top shell node (when its copies number `≤ 3`; their grade is `≤ n` at
capped shells) and every node of grade `1..144`. -/
def selYR : SelRule F γ := selY F γ QPBXY.kT (clsRoot F γ)

theorem selY0_false_iff {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (τ : CLEx L) (σ : SInfo L) :
    selY0 F γ L ω j i t τ σ = false ↔ 1 ≤ σ.grade ∧ σ.grade ≤ 144 := by
  constructor
  · intro h
    obtain ⟨d, hd, -⟩ := (selY_false_iff F γ _ _ τ σ).mp h
    have h1 := effC_pos QPBXY.kT _ σ d hd
    refine ⟨h1, ?_⟩
    by_contra h2
    have : effC QPBXY.kT (clsNone F γ L ω j i t τ σ) σ = none := by
      unfold effC clsNone
      have e2 : ¬ σ.grade ≤ QPBXY.kT.n0 := by show ¬ σ.grade ≤ 144; omega
      simp [show σ.grade ≠ 0 by omega, e2]
    rw [show effF (i := i) (t := t) QPBXY.kT (clsNone F γ) τ σ =
      effC QPBXY.kT (clsNone F γ L ω j i t τ σ) σ from rfl, this] at hd
    cases hd
  · rintro ⟨h1, h2⟩
    exact selY_small F γ QPBXY.kT _ τ σ h1 h2

/-- **Sanity: every budget clause holds for the empty classification** (its classes other than `small`
are empty). So the budget clauses are not contradictory, and they are cheap on their own: the content
of the paper's selection is the COMPLETENESS of the classification (every row without an own-block
witness is classified), which only `YSlotsR` at `selY` sees. -/
theorem budR_clsNone (cut : CutFam F γ) (d : Del) : BudR F γ cut QPBXY.kT (clsNone F γ) d := by
  intro L ω j i t _ τ _ _
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  have hE : ∀ d', d' ≠ .small →
      clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) QPBXY.kT (clsNone F γ) τ) d' = ∅ := by
    intro d' hd'
    ext x
    simp only [clsSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    show ¬ effC QPBXY.kT none _ = some d'
    unfold effC
    split_ifs <;> simp [Ne.symm hd']
  cases d
  · exact ⟨by rw [hE _ (by decide)]; simp, fun x hx => by rw [hE _ (by decide)] at hx; simp at hx⟩
  · trivial
  · exact ⟨plyEmpty _ _ _ _ _ (hE _ (by decide)) (mul_nonneg (by norm_num [QPBXY.kT]) hn)⟩
  · exact ⟨plyEmpty _ _ _ _ _ (hE _ (by decide)) (mul_nonneg (by norm_num [QPBXY.kT]) hn)⟩
  · exact ⟨plyEmpty _ _ _ _ _ (hE _ (by decide)) (mul_nonneg (by norm_num [QPBXY.kT]) hn)⟩
  · exact ⟨plyEmpty _ _ _ _ _ (hE _ (by decide)) (mul_nonneg zero_le_one hn)⟩
  · show ∑ x ∈ clsSet _ _ .short, _ ≤ _
    rw [hE _ (by decide), Finset.sum_empty]
    exact mul_nonneg (by norm_num [QPBXY.kT]) hn

theorem yCertR_selY0 (cut : CutFam F γ) : YCertR F γ cut QPBXY.kT (selY0 F γ) :=
  yCertR_selY F γ cut QPBXY.kT kT_budgets_nonneg _

theorem yCertR_selYR (cut : CutFam F γ) : YCertR F γ cut QPBXY.kT (selYR F γ) :=
  yCertR_selY F γ cut QPBXY.kT kT_budgets_nonneg _

end Closed

section Consumer
open QPBXTCCertP

/-- **Y-TRI at `F3` with the selection `selY kT cls`** (`YCertR` discharged by `yCertR_selY_F3`): the
remaining inputs are those of `yTri_F3` at `sel := selY kT cls`. -/
theorem yTri_F3_selY (P : DisorderLaw) {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    {G : DRGeoP} {C : I1BRun.Consts} {dstar βB u v' K δ0 : ℝ}
    (hT : YThrF3 P γ G C dstar βB u v' K δ0) (cls : YClassR (QXFinal3.F3 P QUConst.qStar) γ)
    (hS : YSlotsR (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) G
      (selY (QXFinal3.F3 P QUConst.qStar) γ QPBXY.kT cls) u v' K δ0)
    (hI : YInertR (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G) :
    YTriStmtP (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
      QPBXY.kT G C dstar :=
  yTri_F3 P hγ hT.bt_pos (drConsts_T3 P hγ hT.bt_pos hT.bt_six hT.bt_eps hT.dstar_nonneg hT.delta)
    hT.cg_ge hT.tag_one hT.u_nonneg hT.v_nonneg hT.K_nonneg hT.δ0_pos hT.up_u hT.up_v hT.up_K hT.up_δ
    _ (yCertR_selY_F3 P γ cls) hS hI

/-- **The field `sel_cert` with `YCertR` discharged**: per `γ`, a classification `cls` and the
remaining Y-TRI residuals (`YThrF3`, `YSlotsR` at `selY kT cls`, `YInertR`) with DR-LINES. -/
theorem selCertField_selY (P : DisorderLaw)
    (h : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      ∃ (G : DRGeoP) (C : I1BRun.Consts) (dstar βB u v' K δ0 : ℝ)
        (cls : YClassR (QXFinal3.F3 P QUConst.qStar) γ),
        YThrF3 P γ G C dstar βB u v' K δ0 ∧
        YSlotsR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) G
          (selY (QXFinal3.F3 P QUConst.qStar) γ QPBXY.kT cls) u v' K δ0 ∧
        YInertR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G ∧
        LinesPairStmtP (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
          G C dstar) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPBXTCSel.SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ
        (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
        QPBXY.kT := by
  refine selCert_field_Y P fun γ hγ => ?_
  obtain ⟨G, C, dstar, βB, u, v', K, δ0, cls, hT, hS, hI, hL⟩ := h γ hγ
  exact ⟨G, C, dstar, βB, u, v', K, δ0, selY _ γ QPBXY.kT cls, hT, yCertR_selY_F3 P γ cls, hS, hI, hL⟩

end Consumer

end QPBXTCCertYC

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPBXTCCertYC
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open CLEx QUCovWeight QPBXTCSel QPBXTCCertP QPBXTCCertY QUY2Erase
variable (F : RuleFam) (γ : ℝ)
variable {F γ}
variable (F γ)

theorem kT_budgets_nonnegg :
    0 ≤ 4 * (QPBXY.kTg Crec).Cch * (QPBXY.kTg Crec).q0 ∧ 0 ≤ 2 * (QPBXY.kTg Crec).CA * (QPBXY.kTg Crec).CG ∧ 0 ≤ 8 * (QPBXY.kTg Crec).Cθ ∧
      0 ≤ (QPBXY.kTg Crec).Bsh := by
  refine ⟨by norm_num [QPBXY.kTg, QPBXY.kT], by norm_num [QPBXY.kTg, QPBXY.kT],
    by norm_num [QPBXY.kTg, QPBXY.kT], QRPC.Adm.Bsh_nonneg⟩

theorem yCertR_selY_F3g (P : DisorderLaw) (γ : ℝ) (cls : YClassR (QXFinal3.F3g Crec P QUConst.qStar) γ) :
    YCertR (QXFinal3.F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (QXFinal3.F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec) (selY (QXFinal3.F3g Crec P QUConst.qStar) γ (QPBXY.kTg Crec) cls) :=
  yCertR_selY _ γ _ (QPBXY.kTg Crec) (kT_budgets_nonnegg (Crec := Crec)) cls

end QPBXTCCertYC
