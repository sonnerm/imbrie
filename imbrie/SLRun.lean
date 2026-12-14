import imbrie.RPLen
import imbrie.SJRule
import imbrie.SLLegal

/-! # SL · the run theorems at the legal parameter set `PSJ`, `parS`, `nSJ`

* `legal_isLong_iff`: `RP.ruleRunS_isLong_iff` along the rule's run (`β′ = 7/8`, `C_ph = 370`):
  the admission test is its norm half at every step.
* Item 4 (crowding on a small volume): `crowded_of_le`, `cap_eq_one`, `one_site_crowded`,
  `one_site_crowded_PSJ`: on a state on `L ≤ s ⌊β n⌋` sites at a clock `≥ k_c` every record of
  grade `n` is crowded and its cap is `1`; in particular on one site at `PSJ` (and at `withRq`)
  every record of grade `≥ 2` at clock `≥ 1`. -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace PX.SL

open MBL ImbrieModel PX.RS PX.RP PX.SB PX.RT

/-! ## The run theorems -/

/-- **The admission test is its norm half along the rule's run at the legal parameters**
(`RP.ruleRunS_isLong_iff` with `β′ = 7/8`; crowding is on from clock 1). -/
theorem legal_isLong_iff (bp : BoxPar) (ω : Disorder) (hω : AJGood.UnitBox ω) {o : ℤ} {L : ℕ}
    (plus : Config L) (D : Diag L) (j : ℕ) :
    let Pr := withRq bp PSJ ω o
    let gate : GateRule L := ruleGate bp Pr ω o
    let Y0 := start Pr nSJ ω o L parS plus
    let R0 := startReg Pr nSJ ω o L parS
    ∀ i : (runStW Pr parS D gate Y0 R0 j).1.st.ord.idx,
      Weak.IsLong Pr (runStW Pr parS D gate Y0 R0 j).1.st i ↔
        Weak.Crowded Pr (runStW Pr parS D gate Y0 R0 j).1.st i ∧
        ∃ t ∈ Weak.shells (runStW Pr parS D gate Y0 R0 j).1.st i,
          ¬ ‖Weak.A Pr (runStW Pr parS D gate Y0 R0 j).1.st i t‖ ≤
            Weak.tS Pr (runStW Pr parS D gate Y0 R0 j).1.st i t := by
  intro Pr gate Y0 R0 i
  have h := legal_params ω hω
  have hH := SJ.withRq_hyp bp PSJ ω o h.1
  exact RP.ruleRunS_isLong_iff D gate θS KS hH.valid (SJ.withRq_small bp PSJ ω o h.2.2.1)
    (SJ.withRq_compat bp PSJ ω o h.2.2.2.1) hω hH.sched (SB.start_inv hH) (7 / 8)
    (by norm_num) (by norm_num) h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 j i

/-! ## Item 4: crowding on a small volume, and the cap -/

/-- A partition of `Fin L` has at most `L` cells. -/
theorem part_n_le {L : ℕ} (Pt : Partition L) : Pt.n ≤ L := by
  have key : ∀ m (hm : m < Pt.n + 1), m ≤ Pt.cut ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := Pt.mono (show (⟨m, by omega⟩ : Fin (Pt.n + 1)) < ⟨m + 1, hm⟩ from
        Fin.mk_lt_mk.2 (by omega))
      omega
  calc Pt.n ≤ Pt.cut (Fin.last Pt.n) := key Pt.n (by omega)
    _ = L := Pt.last

/-- **On a small volume every record is crowded** from the first crowding clock: if
`L ≤ s ⌊β n⌋` (`n` the grade), the booking has at most `L` cells. -/
theorem crowded_of_le {P : Params} {L : ℕ} (X : State L) (hk : P.kc ≤ (X.k : ℕ∞))
    (i : X.ord.idx) (h : L ≤ P.s * ⌊P.β * (X.ord.entry i).grade⌋₊) : Weak.Crowded P X i := by
  refine ⟨hk, ?_⟩
  have h1 := Finset.card_le_univ (X.ord.entry i).book
  rw [Fintype.card_fin] at h1
  exact h1.trans ((part_n_le X.part).trans h)

/-- **A crowded record has cap `1`** (`Weak.cap`: no cap for crowded principals). -/
theorem cap_eq_one {P : Params} {L : ℕ} (X : State L) {i : X.ord.idx} (hc : Weak.Crowded P X i)
    (t : ShellIx X.aIdx) : Weak.cap P X i t = 1 := by
  simp [Weak.cap, hc]

/-- **One site, the legal parameters (any window factor)**: at a clock `≥ 1` every record of
grade `≥ 2` is crowded, and every one of its shells is uncapped. -/
theorem one_site_crowded (P : Params) (hkc : P.kc = 1) (hs : P.s = 3) (hβ : P.β = 15 / 16)
    (X : State 1) (hk : 1 ≤ X.k) (i : X.ord.idx) (hn : 2 ≤ (X.ord.entry i).grade) :
    Weak.Crowded P X i ∧ ∀ t, Weak.cap P X i t = 1 := by
  have hc : Weak.Crowded P X i := by
    refine crowded_of_le X ?_ i ?_
    · rw [hkc]; exact_mod_cast hk
    · rw [hs, hβ]
      have : 1 ≤ ⌊(15 / 16 : ℝ) * (X.ord.entry i).grade⌋₊ := by
        rw [Nat.one_le_floor_iff]
        have : (2 : ℝ) ≤ (X.ord.entry i).grade := by exact_mod_cast hn
        linarith
      omega
  exact ⟨hc, cap_eq_one X hc⟩

theorem one_site_crowded_PSJ (bp : BoxPar) (ω : Disorder) (o : ℤ) (X : State 1) (hk : 1 ≤ X.k)
    (i : X.ord.idx) (hn : 2 ≤ (X.ord.entry i).grade) :
    (Weak.Crowded PSJ X i ∧ ∀ t, Weak.cap PSJ X i t = 1) ∧
      (Weak.Crowded (withRq bp PSJ ω o) X i ∧ ∀ t, Weak.cap (withRq bp PSJ ω o) X i t = 1) :=
  ⟨one_site_crowded PSJ rfl rfl rfl X hk i hn,
    one_site_crowded (withRq bp PSJ ω o) rfl rfl rfl X hk i hn⟩

end PX.SL
