import imbrie.I1OpStep
import imbrie.QFEgEnd
import imbrie.QFEgNeed
import imbrie.QPFRow
import imbrie.QUO2aRun

/-! # QFEgEn · round four, task `eg-en`: the sample half of W4 (`RelModGC`)

* `entry` : `QFEgEnd.EntryStmt L` for every `L` (the ledger entry of a new table is the entry bound of its
  birth), from `AsgSep` and `AsgFin`.
* `birthSec` : `QFEgEnd.BirthSecOfEntryStmt ρ` for every formal row `ρ`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QFEgEn

section State
open MBL Matrix PX PX.PW PX.RS I1OpStep

variable {L : ℕ}

theorem asgA_iff {P : Params} {Z : GState L} {R' : PP.Reg} {bs : List QUO2aRun.Trip}
    {tr : Fin bs.length → unitaryGroup (Config L) ℂ} (hs : QFEgEnd.AsgSep P Z bs)
    (τ : (QUO2aRun.stepDataT P Z R' bs tr).tIdx) (j : Z.st.aIdx) :
    (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ ↔ AsgAtom Z (tB τ) j := by
  show (if h : ∃ τ' : TIx L bs, AsgAtom Z (tB τ') j then some (Classical.choose h) else none) =
    some τ ↔ _
  constructor
  · intro h
    split_ifs at h with hex
    · have h1 := Classical.choose_spec hex
      have h' : Classical.choose hex = τ := Option.some.inj h
      subst h'
      exact h1
  · intro h
    split_ifs with hex
    · exact congrArg some (hs.1 _ _ j (Classical.choose_spec hex) h)
    · exact absurd ⟨τ, h⟩ hex

theorem asgQ_iff {P : Params} {Z : GState L} {R' : PP.Reg} {bs : List QUO2aRun.Trip}
    {tr : Fin bs.length → unitaryGroup (Config L) ℂ} (hs : QFEgEnd.AsgSep P Z bs)
    (τ : (QUO2aRun.stepDataT P Z R' bs tr).tIdx) (q : Z.st.pend.idx) :
    (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ ↔ AsgPend P Z (tC τ) q := by
  show (if h : ∃ τ' : TIx L bs, AsgPend P Z (tC τ') q then some (Classical.choose h) else none) =
    some τ ↔ _
  constructor
  · intro h
    split_ifs at h with hex
    · have h1 := Classical.choose_spec hex
      have h' : Classical.choose hex = τ := Option.some.inj h
      subst h'
      exact h1
  · intro h
    split_ifs with hex
    · exact congrArg some (hs.2 _ _ q (Classical.choose_spec hex) h)
    · exact absurd ⟨τ, h⟩ hex

/-- Sums over filters of equivalent predicates agree (decidability instances are plain arguments, so that
they are unified with the goal instead of being synthesized). -/
theorem sumFilterCongr {α : Type*} [Fintype α] (p q : α → Prop) {ip : DecidablePred p}
    {iq : DecidablePred q} (f : α → ℝ) (h : ∀ j, p j ↔ q j) :
    ∑ j ∈ @Finset.filter α p ip Finset.univ, f j = ∑ j ∈ @Finset.filter α q iq Finset.univ, f j :=
  Finset.sum_congr (Finset.filter_congr fun j _ => h j) fun _ _ => rfl

/-- **(A)** The ledger entry of a new table is the entry bound of its birth. -/
theorem entry (L : ℕ) : QFEgEnd.EntryStmt L := by
  intro P Z R' bs tr cn W ε us hW hε κ S φ tb hsep hfin τ c hc s
  show _ + _ ≤ _ + _
  refine add_le_add (le_of_eq (sumFilterCongr _ _ _ fun j =>
    (asgA_iff (R' := R') (tr := tr) hsep τ j).symm)) ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => QPS2.env_nonneg hW hε _ _ _ _)
  intro q hq
  have hq' := Finset.mem_filter.1 hq
  exact QFEcFrz.cover_stockC P Z R' bs tr hfin τ q ((asgQ_iff (R' := R') (tr := tr) hsep τ q).2 hq'.2)

theorem entBd_mono {P : Params} {Z : GState L} {C B : PP.Iv} {W ε us : ℝ} {κ : Type} {S : Finset κ}
    {φ : κ → Fin L → ℝ} {tb : κ → Z.st.aIdx → ℝ} {ent ent' : κ → ℝ}
    (h : QFEgEnd.EntBd P Z C B W ε us S φ tb ent) (hle : ∀ c ∈ S, ent c ≤ ent' c) :
    QFEgEnd.EntBd P Z C B W ε us S φ tb ent' :=
  fun c hc s => (h c hc s).trans (hle c hc)

end State

section Row
open MBL Matrix PX PX.PW PX.RS I1OpStep QUO2aRun QPFRow QFEgNeed

/-- **(B)** `EntryUnif` gives the read interface at the canonical ledger. -/
theorem birthSec (ρ : FormalRow) : QFEgEnd.BirthSecOfEntryStmt ρ := by
  intro Pr S Wc ε us φ θS hW hε hent hfacts hclip hunif x y hxy b hb
  obtain ⟨hb1, hT⟩ := Finset.mem_filter.1 hb
  obtain ⟨hbc, hmem⟩ := (mem_bixG ρ).1 hb1
  have hcl := hclip b hb
  obtain ⟨j, q⟩ := b
  have hmem' : q ∈ (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j := hmem
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hmem'
  have hT' : ρ.tst (j, ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j).get i) := hT
  let τ : TIx ρ.L ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j) := ⟨i, hcl⟩
  have hf := hfacts x y hxy j hbc
  have h1 := hent _ _ _ _ _ ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).cnj j) Wc ε us hW hε S φ
    ((QFEcFrz.ledC (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y) Wc ε us φ).z j)
    hf.1 hf.2 τ
  exact entBd_mono h1 (fun c hc => hunif x y hxy j hbc τ hT' c hc)

end Row
end QFEgEn
