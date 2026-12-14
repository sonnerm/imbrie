import imbrie.PWRunT1
import imbrie.PWStepPres
import imbrie.PWWeakPres
import imbrie.RSDefs

/-! # RP · ports in Lean: definitions (`RP_workorder.md`)

Four ports of `state_of_proof.md` §7 item 4, as definitions beside the PX/PW/RS ones (nothing
existing is changed; the changes that cannot be avoided are proposals in `RP_log.md` §2).

* **§1 Boxes and the radius-scaled gate** (D7.1, D7.6, `rule_spec.md` 1.2 (X8), G5): the reach
  `h_k`, the context `I_g`, the boxes `Q_g`, `Q_B` (on `ℤ`, cut to `Λ`), the pass threshold
  `r_{Q_g} ε^{κ n}`, the gate threshold `r_{Q_B} ε^{κ_B a}`, the mask clause and `ruleGate`, an
  instance of RS's `gapGate`. The pass side (W4ʰ) needs a change of `Weak.fd` (proposal T); here
  only its number `thrG` is defined.
* **§2 (ZN)**: the words of a zero residual (`ZWord`), the pass `gpassZ` (= `gpass` plus the
  `Z`-words in the pending ledger and their weight in `N^R`).
* **§3 Generic runs**: a run over any pass (`GRunW`), the laws a pass must satisfy for T1′
  (`PassLaws`), no initial state (the start is a hypothesis: the prefix is a later port).

The prefix link of the first round (§4: `SchedP`, `shiftP`, `relabelG`, `unrel`, `castData`,
`rinv_relabel`) was deleted after F1 (`Valid.one_le_a0`): RS's `Sched` itself admits rule-legal
registers, and the run after the prefix starts at PX clock `1` (`RPPrefix.StartInv`). -/

noncomputable section
open scoped Classical
open Finset

namespace PX.RP

open MBL ImbrieModel PX.PW PX.RS

/-! ## §1 Boxes, thresholds, the gate -/

/-- Constants of the boxes and of the gate (`rule_spec.md` 1.1, (X7), (X8), G5): `K_cmp`, `C_inv`
(integers, as in the rule), the mask level `τ_0`, the gate exponent `κ_B`, and the first regular
PX clock `k0` (the reach starts there: `h_{−1} = 0`; after F1 the run of the rule starts at PX
clock `1`, so the rule's value is `k0 = 1`). -/
structure BoxPar where
  Kcmp : ℕ
  Cinv : ℕ
  τ0 : ℝ
  κB : ℝ
  k0 : ℕ

section Boxes
variable (bp : BoxPar) (P : Params)

/-- **The reach** `h_{k−1}` before PX clock `k`: `Σ_{k0 ≤ i < k} (C_inv + K_cmp + 3) a_i`
(`h_{−1} = 0`, `h_k = h_{k−1} + (C_inv + K_cmp + 3) a_k`; regular clocks only). -/
def reach (k : ℕ) : ℕ := ∑ i ∈ Finset.Ico bp.k0 k, (bp.Cinv + bp.Kcmp + 3) * P.a i

/-- A register interval (volume coordinates) as an `Ival` of `ℤ` (absolute coordinates). -/
def absIv (o : ℤ) (J : PP.Iv) : Birth.Geometry.Ival :=
  Birth.Geometry.Ival.ofEnds (o + J.lo) (o + J.hi)

/-- **A box**: the `r`-site collar of the register interval `J`, cut to `Λ = [o, o + L − 1]`
(the rule's `Λ̂` is not defined in `rule_spec.md`; `RP_log.md` §6 (f)). -/
def boxOf (o : ℤ) (L : ℕ) (J : PP.Iv) (r : ℕ) : Birth.Geometry.Ival :=
  Birth.Geometry.Ival.clip o L ((absIv o J).pad r)

/-- The coordinate radius of the box (`BirthRecords.radius`). -/
def rad (ω : Disorder) (Q : Birth.Geometry.Ival) : ℝ := Birth.Records.radius Q ω

/-- **The context** `I_g` (X8): the full preimage of the quotient collar of radius `12 a_k` of
`I(Σ_g)` under the stored cells of the register. -/
def ctxG {L : ℕ} (R : PP.Reg) (X : State L) (i : X.ord.idx) : PP.Iv :=
  PP.preimage R.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k)

/-- **The box** `Q_g = I_g^{(h_{k−1}+1)} ∩ Λ` (X8). -/
def boxG {L : ℕ} (o : ℤ) (R : PP.Reg) (X : State L) (i : X.ord.idx) : Birth.Geometry.Ival :=
  boxOf o L (ctxG P R X i) (reach bp P X.k + 1)

/-- **The pass threshold of W4ʰ**: `δ_g = r_{Q_g} ε^{κ n}`, `n = p_g`. -/
def thrG {L : ℕ} (ω : Disorder) (o : ℤ) (R : PP.Reg) (X : State L) (i : X.ord.idx) : ℝ :=
  rad ω (boxG bp P o R X i) * P.δ (X.ord.entry i).grade

/-- **The box of a birth** `Q_B = (S_B^{(K_cmp a)})^{(h_{k−1} + C_inv a + 3)} ∩ Λ` (X8). -/
def boxB {L : ℕ} (o : ℤ) (Z : GState L) (R : PP.Reg) (B : PP.Iv) : Birth.Geometry.Ival :=
  boxOf o L (guardIv Z R B) (bp.Kcmp * P.a Z.st.k + (reach bp P Z.st.k + bp.Cinv * P.a Z.st.k + 3))

/-- **The gate threshold** `r_{Q_B} ε^{κ_B a}` (G5). -/
def thrB {L : ℕ} (ω : Disorder) (o : ℤ) (Z : GState L) (R : PP.Reg) (B : PP.Iv) : ℝ :=
  rad ω (boxB bp P o Z R B) * P.ε ^ (bp.κB * P.a Z.st.k)

/-- **The mask clause** (X7, G5): `Q_B ∩ Λ` contains a hard site `|Γ_x| ≥ τ_0`. -/
def hardB {L : ℕ} (ω : Disorder) (o : ℤ) (Z : GState L) (R : PP.Reg) (B : PP.Iv) : Bool :=
  decide (∃ x ∈ (boxB bp P o Z R B).sites, bp.τ0 ≤ |transverse ω x|)

/-- **The rule's gate** (G5): RS's `gapGate` with the radius-scaled threshold and the mask. -/
def ruleGate {L : ℕ} (ω : Disorder) (o : ℤ) : GateRule L := fun Z R C B =>
  gapGate P (thrB bp P ω o Z R) (hardB bp P ω o Z R) Z R C B

/-- A hard site in a box bounds its radius from below (`r_Q ≥ τ_0`). -/
theorem radius_ge_of_hard {ω : Disorder} {Q : Birth.Geometry.Ival} {τ0 : ℝ} (hτ : 0 ≤ τ0)
    {x : ℤ} (hx : x ∈ Q.sites) (h : τ0 ≤ |transverse ω x|) : τ0 ≤ rad ω Q := by
  unfold rad Birth.Records.radius
  apply Real.le_sqrt_of_sq_le
  have h1 : τ0 ^ 2 ≤ transverse ω x ^ 2 := by
    rw [← sq_abs (transverse ω x)]; exact pow_le_pow_left₀ hτ h 2
  have h2 : field ω x ^ 2 + transverse ω x ^ 2 ≤
      ∑ y ∈ Q.sites, (field ω y ^ 2 + transverse ω y ^ 2) :=
    Finset.single_le_sum (f := fun y => field ω y ^ 2 + transverse ω y ^ 2)
      (fun y _ => by positivity) hx
  have h3 : 0 ≤ ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [sq_nonneg (field ω x)]

/-- **A gate that passes** has a hard site in `Q_B`, hence `r_{Q_B} ≥ τ_0`, and every gap of every
slice is `≥ r_{Q_B} ε^{κ_B a}`. -/
theorem ruleGate_pass {L : ℕ} {ω : Disorder} {o : ℤ} {Z : GState L} {R : PP.Reg} {C B : PP.Iv}
    (hτ : 0 ≤ bp.τ0) (h : ruleGate bp P ω o Z R C B = true) :
    bp.τ0 ≤ rad ω (boxB bp P o Z R B) ∧
    ∀ e : BHFibers.Outside (clip L B),
      ∃ hh : (BHFibers.slice (clip L B) (birthOp P Z C B) e).IsHermitian,
        ∀ x y, x ≠ y → thrB bp P ω o Z R B ≤ |hh.eigenvalues x - hh.eigenvalues y| := by
  simp only [ruleGate, gapGate, Bool.and_eq_true, decide_eq_true_eq, hardB] at h
  obtain ⟨⟨x, hx, hh⟩, hg⟩ := h
  exact ⟨radius_ge_of_hard hτ hx hh, hg⟩

end Boxes

/-! ## §2 (ZN): words of a zero residual -/

section Zero
variable {L : ℕ} (P : Params) (X : State L)

/-- Selected records whose residual is zero: under (ZN) their words are formed. -/
abbrev ZSeed := {i // i ∈ Weak.sel P X ∧ Weak.R P X i = 0}

/-- **(ZN) words**: a zero residual `R_g = 0` (`g` selected) and `m ≥ 1` accepted shells retained
against the base `B_g` (the bracket rule of an `R`-word, `Weak.Retained` with `sBook = B_g`). -/
abbrev ZWord := Σ m : ℕ, {w : ZSeed P X × (Fin m → Weak.AccIx P X) //
  1 ≤ m ∧ WeakB.RetK (P := P) (Weak.base X w.1.1) w.2}

namespace ZWord
variable {P X}

def seed (w : ZWord P X) : X.ord.idx := w.2.1.1.1
theorem seed_sel (w : ZWord P X) : w.seed ∈ Weak.sel P X := w.2.1.1.2.1
theorem seed_R (w : ZWord P X) : Weak.R P X w.seed = 0 := w.2.1.1.2.2
def shells (w : ZWord P X) : Fin w.1 → Weak.AccIx P X := w.2.1.2

/-- The coefficient of the seed kind: `1/m!` for a refused (long) `g`, `1/(m+1)!` for a short
one (`Weak.coef` of `.long`, `.res`). -/
def coef (w : ZWord P X) : ℝ :=
  if Weak.IsLong P X w.seed then 1 / w.1.factorial else 1 / (w.1 + 1).factorial

def op (w : ZWord P X) : Op L := ((w.coef : ℝ) : ℂ) • Weak.nest P X (Weak.R P X w.seed) w.shells
def grade (w : ZWord P X) : ℕ :=
  (X.ord.entry w.seed).grade + ∑ i, Weak.tGrade P X (w.shells i).1.1 (w.shells i).1.2
/-- `c_m α_{R_g} ∏ α_t`, as `Weak.wWeight` of an `R`-word (seed weight `Rweight`). -/
def weight (w : ZWord P X) : ℝ :=
  (2 ^ w.1 / w.1.factorial : ℝ) * Weak.Rweight P X w.seed *
    ∏ i, Weak.tWeight P X (w.shells i).1.1 (w.shells i).1.2
/-- The extent: `B_g ∪ ⋃ Σ_t` (as `Weak.wBook` of an `R`-word). -/
def ext (w : ZWord P X) : Finset (Fin X.part.n) :=
  Weak.base X w.seed ∪ univ.biUnion fun i => Weak.tBook X (w.shells i).1.1 (w.shells i).1.2

/-- The pending record of a (ZN) word (anchor of `g`). -/
def rec (w : ZWord P X) : PRecord L X.part.n :=
  ⟨⟨w.op, w.grade, (X.ord.entry w.seed).anchor, w.weight, w.ext⟩, w.ext⟩

/-- A word of a zero seed is zero (multilinearity; `nest_zero`). -/
theorem op_eq_zero (w : ZWord P X) : w.op = 0 := by
  unfold op; rw [w.seed_R, nest_zero P w.shells, smul_zero]

end ZWord

/-- **The pending ledger of the (ZN) pass**: that of W10′, then the (ZN) words. -/
def pendWZ : PLedger L X.part.n where
  idx := (pendW' P X).idx ⊕ ZWord P X
  entry
    | .inl q => (pendW' P X).entry q
    | .inr z => z.rec

/-- **The intermediate state of the (ZN) pass**: `wstate` with the (ZN) words pending and their
weights in `N^R`. -/
def wstateZ : State L :=
  { wstate P X with
    pend := pendWZ P X
    Nres := fun y p => (wstate P X).Nres y p + ∑' z : ZWord P X, z.rec.resW y p }

/-- Origins: a (ZN) word gets the origin `o_g` of its seed (`nz = false`). -/
def passOrigZ (Y : GState L) : (pendWZ P Y.st).idx → (passGeo P Y).oIdx
  | .inl q => passOrig P Y q
  | .inr z => .inr ⟨z.seed, z.seed_sel⟩

/-- **The rule's weak pass under (ZN)** on `(X, 𝔊)`: same register as `gpass`. -/
def gpassZ (Y : GState L) : GState L where
  st := wstateZ P Y.st
  geo := passGeo P Y
  orig := passOrigZ P Y

theorem gpassZ_k (Y : GState L) : (gpassZ P Y).st.k = Y.st.k := rfl
theorem gpassZ_U (Y : GState L) : (gpassZ P Y).st.U = Weak.newU P Y.st := rfl

end Zero

/-! ## §3 Runs over a pass -/

/-- A weak pass on `GState L`. -/
abbrev Pass (L : ℕ) := GState L → GState L

/-- **The laws of a pass that T1′ consumes** (the items `gweak_*` of `PWRunT1.GRun.inv_upTo`),
from `GInv` before the pass; with the clock and the frame (`T5′`, `T6′`). -/
structure PassLaws (P : Params) (ω : Disorder) (o : ℤ) {L : ℕ} (pass : Pass L) : Prop where
  clock : ∀ Y, (pass Y).st.k = Y.st.k
  U : ∀ Y, (pass Y).st.U = Weak.newU P Y.st
  inter : ∀ Y, GInv P ω o Y → InterWF P ω o (pass Y).inter
  hist : ∀ Y, GInv P ω o Y → GHist P ω o (pass Y).st
  gf : ∀ Y, GInv P ω o Y → (pass Y).st.GradedFinite
  pend : ∀ Y, GInv P ω o Y → PendInter P (pass Y)
  j10 : ∀ Y, GInv P ω o Y → J10GI P (pass Y)

/-- **A gated run over a pass**, from an arbitrary state (`st 0`; no `init`): at every step the
pass, then a gated step. -/
structure GRunW (P : Params) (L : ℕ) (pass : Pass L) where
  st : ℕ → GState L
  step : ∀ k, GData (pass (st k))
  next : ∀ k, st (k + 1) = (step k).out
  gated : ∀ k, IsGated P (step k)

end PX.RP
