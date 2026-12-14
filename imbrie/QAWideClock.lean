import imbrie.QAWide
import imbrie.QAWideDistance
import imbrie.QAGaugeBudget
import imbrie.QAGaugeCarryReach
import imbrie.QAGaugeCarryRow
import imbrie.QAGaugeCarrySmall
import imbrie.QAGaugeCarryTail
import imbrie.QAGaugeCarryZone
import imbrie.QAGaugeDistance
import imbrie.QAGaugeEnvelope
import imbrie.QAGaugeGuardCost
import imbrie.QAGaugePinchPlan
import imbrie.QAGaugeZoneGeometry

/-! # Clock charges with the larger spatial window
Count the exposed words using the actual number of sites throughout.
For the final exponent, the floor is multiplied by 512 and the rate
divided by the same factor. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS

namespace QAWide
open QAGauge

section Geom
variable {L : ℕ} {Y : GState L} {F : QPRun.RuleFam} {γ : ℝ} {c : QPT2Cat.T2Class}
  {T : QPT2Cat.T2Par} {e : CD.Key} {n : ℕ} {v : Fin c.rows.length}
  {C : I1BRun.Consts} {dstar : ℝ} {Pl : QPBXTCCert.Plan T F γ L e n c C dstar}
  {G : QPBXTCCertP.DRGeoP} {o : QPBXTCCertP.OwnW} {h : QPT2Cat.KRow}
  {j : Y.st.aIdx} {p : ℕ} {s y : Fin L} {α : ℝ} {I : Finset (Fin L)}

theorem kind_window (hbox : 2 ≤ C.Cbox) (hD : G.dist = fun c h k => QPGeoFz.distK c h k / 512)
    (hSafe : ∀ a, G.safe c (c.rows.get v) a → QPGeoFz.safeK F γ 1024 c (c.rows.get v) a)
    (hP : QPBXTCCertP.AdmP G Pl) (ho : QPBXTCCertP.OwnAt G Pl v o)
    (hact : QRM11N.ActInLam L c) (hBS : ∀ a ∈ c.piv, a ∈ c.hist ∧ a.B.Sub a.S)
    (hp : 1 ≤ p) (hS : (y.val : ℤ) ∈ QPGeoFz.S0 c (c.rows.get v))
    (hgrade : ∀ a, o = .core a → a ∈ c.hist → a.k < (c.rows.get v).t →
      (y.val : ℤ) ∈ QPGeoFz.qS a → (F.P γ).a (a.k+1) ≤ p)
    (k : QPT2Cat.crd (QPT2Cat.QuC e)) (hk : k ∈ QPDR.piv (Pl.d.pivot (Pl.d.group v))) :
    2 * (512 * QPGeoFz.floorK C dstar (Pl.kind v k)) ≤ 1024 * (p : ℝ) ∨
      2 * (512 * QPGeoFz.floorK C dstar (Pl.kind v k)) ≤ |((k.1.1 - (y.val : ℤ) : ℤ) : ℝ)| := by
  simp only [← mul_assoc,show (2:ℝ)*512=1024 by norm_num]
  have h1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  cases hpv : Pl.d.pivot (Pl.d.group v) k with
  | none =>
    have he := (Finset.mem_filter.1 hk).2
    simp [hpv] at he
  | some w =>
    by_cases hw : w = v
    · subst w
      cases o with
      | free z =>
        obtain ⟨a,-,-,-,-,-,hk,-⟩ := (show QPBXTCCertP.FreeOwnAt Pl v z from ho)
        rw [hk k hpv,QPGeoFz.floorK]
        exact Or.inl (by linarith)
      | core a =>
        obtain ⟨hmem,ht,⟨u,hu,hu'⟩,hsafe,hpivot,htag,hkind,-⟩ :=
          (show QPBXTCCertP.CoreOwnAtP G Pl v a from ho)
        have hhi : 0 ≤ a.S.hi :=
          ((hact _ (List.get_mem _ v) u hu).1.trans hu'.2).trans (hBS a hmem).2.2
        rw [hkind k hpv,htag,QPGeoFz.floorK]
        have hle := mul_le_mul_of_nonneg_left
          (show min 1 (dstar / C.Cbox) * ((F.P γ).a (a.k + 1) : ℝ) ≤ ((F.P γ).a (a.k + 1) : ℝ)
            from mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_left ..)) (by norm_num : (0:ℝ) ≤ 1024)
        by_cases hq : (y.val : ℤ) ∈ QPGeoFz.qS a
        · have htag' := hgrade a rfl (hBS a hmem).1 ht hq
          exact Or.inl (hle.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 htag') (by norm_num)))
        · exact Or.inr (hle.trans (off_core_far (hSafe a hsafe) hhi hS hq k.1.1
            (((hpivot k).1 hpv).imp_right fun h => ⟨congrArg Prod.fst h.1,h.2⟩)))
    · rw [(hP.1 v).2 k w hpv hw,hD]
      split
      next hpos =>
        rw [QPGeoFz.floorK,← mul_div_assoc]
        refine Or.inr (le_trans ?_ (distK_to_affected c (c.rows.get v) k.1 hS))
        rw [div_le_iff₀ (by linarith : 0 < C.Cbox),mul_comm]
        have hd : 0 ≤ QPGeoFz.distK c (c.rows.get v) k.1 := by linarith
        linarith [mul_le_mul_of_nonneg_left hbox hd]
      next =>
        rw [QPGeoFz.floorK]
        exact Or.inl (by linarith)

theorem interval_bound {Cφ : ℝ} {M : ℕ} (hc : 0 < Cφ) (hM : 1024+Cφ ≤ M)
    (hcI : I.card ≤ 183 * p) (hint : PKOutputs.IsInterval I)
    {u : Fin L} (hu : u ∈ I) (z : ℤ) (t : Fin L) (ht : t ∈ I) :
    |(((u.val : ℤ) - z : ℤ) : ℝ)| ≤
      M * max (p : ℝ) (|(((t.val : ℤ) - z : ℤ) : ℝ)| / Cφ) ∧
    1024 * (p : ℝ) ≤ M * max (p : ℝ) (|(((t.val : ℤ) - z : ℤ) : ℝ)| / Cφ) := by
  have hv : |((u.val : ℤ) - (t.val : ℤ) : ℤ)| ≤ (183 : ℤ) * p := by
    have h₁ := PX.LR.span_le_card hint hu ht
    have h₂ := PX.LR.span_le_card hint ht hu
    apply abs_le.2
    constructor <;> omega
  have ht' : |(((u.val : ℤ) - (t.val : ℤ) : ℤ) : ℝ)| ≤ 183 * (p : ℝ) := by exact_mod_cast hv
  let a := max (p : ℝ) (|(((t.val : ℤ) - z : ℤ) : ℝ)| / Cφ)
  have hpa : (p : ℝ) ≤ a := le_max_left ..
  have ha : 0 ≤ a := (Nat.cast_nonneg _).trans hpa
  have hta : |(((t.val : ℤ) - z : ℤ) : ℝ)| ≤ a * Cφ := (div_le_iff₀ hc).1 (le_max_right ..)
  have hMa := mul_le_mul_of_nonneg_right hM ha
  change _ ≤ M * a ∧ _ ≤ M * a
  have hu' := abs_sub_le (u.val : ℝ) (t.val : ℝ) z
  push_cast at ht' hta ⊢
  have hca : 0 ≤ Cφ * a := mul_nonneg hc.le ha
  constructor <;> linarith

end Geom
section Bound
variable {L : ℕ} {Y : GState L} {A : Finset Y.st.aIdx} {M : ℕ} {φ : Fin L → ℝ}
    {W ε us : ℝ}

theorem original_reach {Cφ : ℝ} {z : ℤ} {j : Y.st.aIdx} {p : ℕ} {s y : Fin L}
    {α : ℝ} {I : Finset (Fin L)} {f : ℝ}
    (hc : 0 < Cφ) (hM : 1024+Cφ ≤ M) (hj : (Y.st.atom j).kind = .pos p s α I)
    (hp : 1 ≤ p) (hs : s ∈ I) (hint : PKOutputs.IsInterval I) (hcI : I.card ≤ 183 * p)
    (hy : y ∈ I) (hf : 2*f ≤ 1024*(p : ℝ) ∨ 2*f ≤ |((z - (y.val : ℤ) : ℤ) : ℝ)|) :
    let ψ := fun t : Fin L => |(((t.val : ℤ) - z : ℤ) : ℝ)| / Cφ
    |anchor (Y.st.atom j) - z| ≤ (M : ℤ) * (↑(originalLevel Y ψ j) + 1) ∧
    exitGrade M f ≤ originalLevel Y ψ j ∧
    2*f ≤ M * max ((Y.st.atom j).grade : ℝ) (QRS4C.sFloor ψ (I1RLDefs.kindSupp (Y.st.atom j).kind)) := by
  intro ψ
  have hn : I.Nonempty := ⟨s,hs⟩
  obtain ⟨t,ht,he⟩ := Finset.exists_mem_eq_inf' hn ψ
  have hflo : QRS4C.sFloor ψ (I1RLDefs.kindSupp (Y.st.atom j).kind) = ψ t := by
    rw [hj,I1RLDefs.kindSupp,Finset.insert_eq_of_mem hs,QRS4C.sFloor,dite_eq_left hn]
    exact he
  unfold originalLevel
  rw [hflo]
  simp only [anchor, Atom.grade, hj]
  have hs' := (interval_bound hc hM hcI hint hs z t ht).1
  obtain ⟨hy',h2⟩ := interval_bound hc hM hcI hint hy z t ht
  constructor
  · have h := hs'.trans (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (Nat.cast_nonneg M))
    unfold ψ
    exact_mod_cast h
  · have hex : 2*f ≤ (M : ℝ) * max (p : ℝ) (ψ t) := by
      rcases hf with hf | hf
      · exact hf.trans h2
      · rw [Int.cast_sub,abs_sub_comm] at hf
        rw [Int.cast_sub] at hy'
        exact hf.trans hy'
    refine ⟨max_le (hp.trans (Nat.le_floor (le_max_left ..))) (Nat.floor_mono ?_),hex⟩
    apply (div_le_iff₀ (by linarith : 0 < (M : ℝ))).2
    rw [mul_comm _ (M : ℝ)]
    exact hex

end Bound

namespace Charge
open QAGauge.Track
variable {L : ℕ} {Z : GState L} {V G : Finset (Fin L)} {C D : ℝ}
  {P : Params} {R : PP.Reg} {bs : List QUO2aRun.Trip} {t : Fin bs.length → unitaryGroup (Config L) ℂ}
  {c : QPT2Cat.T2Class} {h : QPT2Cat.KRow} {o : QPBXTCCertP.OwnW} {j : ℕ} {Cφ f : ℝ} {M : ℕ} {z : ℤ}

def Close (L : ℕ) (P : Params) (c : QPT2Cat.T2Class) (h : QPT2Cat.KRow) (o : QPBXTCCertP.OwnW) (z : ℤ) (f : ℝ) : Prop :=
  ∀ (p : ℕ) (y : Fin L), 1 ≤ p → y ∈ insideS0 L c h →
    (∀ b, o = .core b → b ∈ c.hist → b.k < h.t → (y.val : ℤ) ∈ QPGeoFz.qS b → P.a (b.k+1) ≤ p) →
      2 * f ≤ 1024 * (p : ℝ) ∨ 2 * f ≤ |((z - (y.val : ℤ) : ℤ) : ℝ)|

theorem waiting_reach (hc : 0 < Cφ) (hM : 1024+Cφ ≤ M) {q : Z.st.pend.idx}
    (hp : 1 ≤ (Z.st.pend.entry q).grade)
    (h : 2*f ≤ 1024*((Z.st.pend.entry q).grade : ℝ) ∨
      2*f ≤ |((z - ((Z.st.pend.entry q).anchor.val : ℤ) : ℤ) : ℝ)|) :
    (info Z (.inr q)).reach M z (ψ z Cφ) f := by
  let y := (Z.st.pend.entry q).anchor
  let p := (Z.st.pend.entry q).grade
  let u := max (p : ℝ) (ψ z Cφ y)
  have h0 : 0 ≤ u := (Nat.cast_nonneg p).trans (le_max_left ..)
  have hx : |(((y.val : ℤ) - z : ℤ) : ℝ)| ≤ u * Cφ :=
    (div_le_iff₀ hc).1 (le_max_right ..)
  have hMa := mul_le_mul_of_nonneg_right hM h0
  have hca : 0 ≤ Cφ * u := mul_nonneg hc.le h0
  have hu : |(((y.val : ℤ) - z : ℤ) : ℝ)| ≤ M * u := by linarith
  have hp' : (p : ℝ) ≤ u := le_max_left ..
  have hf : 2*f ≤ M * u := by
    rcases h with h|h
    · change 2*f ≤ 1024 * (p : ℝ) at h
      linarith
    · rw [Int.cast_sub,abs_sub_comm] at h
      rw [Int.cast_sub] at hu
      exact h.trans hu
  simp only [Entry.reach,Entry.shell,Entry.radius,info]
  refine ⟨hp,?_,max_le (hp.trans (Nat.le_floor (le_max_left ..))) (Nat.floor_mono ?_),hf⟩
  · have h := hu.trans (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (Nat.cast_nonneg M))
    change |(y.val : ℤ) - z| ≤ (M : ℤ) * (↑⌊u⌋₊ + 1)
    exact_mod_cast h
  · apply (div_le_iff₀ (by linarith : 0 < (M : ℝ))).2
    rw [mul_comm _ (M : ℝ)]
    exact hf

theorem seat_reach (hc : 0 < Cφ) (hM : 1024+Cφ ≤ M) (hm : Monotone P.a)
    (ha : QULh.AsgMR P Z (I1OpRun.birthsAt c.hist j) V)
    (hs : Survivor P c.hist j Z)
    (hp : PendingInside P Z (I1OpRun.birthsAt c.hist j))
    (h2 : PW.P2 Z) (hl : LocalMass V Z C D)
    (hclose : Close L P c h o z f)
    {t : Fin (I1OpRun.birthsAt c.hist j).length → unitaryGroup (Config L) ℂ} {i : Name Z}
    (hi : i ∈ seats P Z R (I1OpRun.birthsAt c.hist j) t (insideS0 L c h)
      (chooseAt (insideS0 L c h) V o j)) :
    (info Z i).reach M z (ψ z Cφ) f := by
  have he := seats_eligible ha (fun _ hb => hb.1) hi
  obtain ⟨τ,_,hi⟩ := Finset.mem_biUnion.1 hi
  rcases i with i|q
  · obtain ⟨hb,hA,⟨p,s,α,I,hk⟩,hd⟩ := seat_left hi
    obtain ⟨hp',hs',hint,hcard⟩ := hl.origin i he.2 p s α I hk
    rw [hk,I1RLDefs.kindSupp,Finset.insert_eq_of_mem hs'] at hd
    obtain ⟨y,hy,hy'⟩ := Finset.not_disjoint_iff.1 hd
    have hcnt := hclose p y hp' hy' (by
      intro b hb' ht _ hq
      have ht' : b.k < j := by
        by_contra hn
        have hh := hb.2.2.2 ⟨b,hb',Nat.le_of_not_gt hn⟩
        have hmem : y ∈ ownCore L o := by
          rw [hb']
          exact mem_clip.2 (Finset.mem_Icc.1 hq)
        have hb'' := (ha.asg _ (List.get_mem _ _) τ.2 hb.1).atom i (assigned_A hA)
        refine Finset.disjoint_left.1 hh (hb'' (Finset.mem_union_right _ ?_)) hmem
        rw [hk,I1RLDefs.kindSupp]
        exact Finset.mem_insert_of_mem hy
      exact hs.tag (h := {h with t := j}) (c := c) hm hk ht ht' hy hq)
    exact ⟨hp'.trans_eq (by simp only [info,Atom.grade,hk]),original_reach hc hM hk hp' hs' hint hcard hy hcnt⟩
  · obtain ⟨hb,hA⟩ := seat_right hi
    have hy := hp τ q (assigned_Q hA) (h2.sub q (h2.anchor q))
    have hp' := hl.grade q he.2 he.1
    refine waiting_reach hc hM hp' (hclose _ _ hp' (hb.2.1 hy) ?_)
    intro b hb' _ _ hq
    apply False.elim
    refine Finset.disjoint_left.1 hb.2.2.1 hy ?_
    rw [hb']
    exact mem_clip.2 (Finset.mem_Icc.1 hq)


variable {W ε us a f : ℝ} {M : ℕ}
theorem tail_small (hW : 0 ≤ W) (hε : 0 < ε) (hsmall : ε ≤ 1 / 10^12)
    (hD : 4 * Dcost * ε ≤ 4) (hM : M ≤ 200000)
    (ha : 0 ≤ a) (hw : W ≤ ε ^ (-a)) (hus : a + 2 ≤ us) :
    tail Dcost W ε us M f ≤ 1 / 100 := by
  have hd := Dcost_one
  let q := 4 * Dcost * ε ^ us
  obtain ⟨hq,hqε⟩ := cost_ratio hε hsmall hD ha hus
  have hq0 : 0 ≤ q := by unfold q; positivity
  have hq1 : q < 1 := hqε.trans_lt (by linarith)
  have hpow : q ^ exitGrade M f ≤ q :=
    (pow_le_pow_of_le_one hq0 hq1.le (le_max_left 1 _)).trans_eq (pow_one _)
  have hwq : W * q ^ exitGrade M f ≤ 4 * ε := by
    refine (mul_le_mul hw (hpow.trans hq) (by positivity) (by positivity)).trans_eq ?_
    rw [mul_left_comm,← Real.rpow_add hε,show -a + (a + 1) = 1 by ring,Real.rpow_one]
  change 2 * W * (2 * M + 1) * q ^ exitGrade M f / (1 - q) ≤ _
  rw [div_le_iff₀ (sub_pos.2 hq1)]
  calc
    _ = 2 * (2 * M + 1) * (W * q ^ exitGrade M f) := by ring
    _ ≤ 2 * (2 * (200000 : ℝ) + 1) * (4 * ε) :=
      mul_le_mul (by have h : (M : ℝ) ≤ 200000 := by exact_mod_cast hM
                     linarith) hwq (by positivity) (by norm_num)
    _ ≤ _ := by unfold q; linarith

section Bound
variable {L : ℕ} {N : ℕ} {T : QUNv.TwoRun L} {B : Chosen T} {V : ℕ → Finset (Fin L)}
  {G : Finset (Fin L)} {C : I1BRun.Consts} {Ld : QPGeoFz.Ledg} {dstar ε W us a : ℝ} {M : ℕ}
  {z : ℤ} {φ : Fin L → ℝ} {k : QUBxRowsDR.PK}

theorem charges_le (hl : Ranges Ld C dstar ε) (hεb : ε ≤ QPConstEx.δT)
    (hx : Extra T N B G V) (hv : ∀ j, j+1 < N → V (j+1) ⊆ V j)
    (hL : Later T N) (h : ∀ j < N, LocalMass (V j) (T.zA j) QPConstEx.CresT (32 * QPConstExCI.DsT))
    (hW : 0 ≤ W) (ha : 0 ≤ a) (hw : W ≤ ε ^ (-a)) (hM : M ≤ 200000)
    (hus : a + 2 ≤ us - Ld.r / 512 * M / 2)
    (hg : ∀ i ∈ costs T B G N, (data T i).reach M z φ (512 * QPGeoFz.floorK C dstar k)) :
    charges T B G N W ε us φ ≤ QPGeoFz.frameFz C dstar k * (1 / 100) := by
  have hε := hl.ok.eps_pos.trans_eq hl.eq
  have hd := Dcost_le hεb
  have hs := hl.small
  have hq : 4 * Dcost * ε ^ (us - Ld.r / 512 * M / 2) < 1 :=
    (cost_ratio hε hs hd ha hus).2.trans_lt (by linarith)
  have hreg := costs_grade (C := QPConstEx.CresT) (D := 32 * QPConstExCI.DsT) hx hv hL
    (by linarith [QPConstEx.CresT_ge_two]) (by linarith [QPConstExCI.one_le_DsT])
    h (fun i hi => (hg i hi).1)
  have hr : ε ^ (Ld.r / 512 * (512 * QPGeoFz.floorK C dstar k)) ≤ QPGeoFz.frameFz C dstar k := by
    rw [show Ld.r / 512 * (512 * QPGeoFz.floorK C dstar k) = Ld.r * QPGeoFz.floorK C dstar k by ring,← hl.eq]
    exact hl.ok.fr k
  refine (costs_tail hW hε (by linarith) (div_nonneg hl.pos.le (by norm_num : (0:ℝ) ≤ 512)) Dcost_one (by linarith) hq hreg hg).trans ?_
  exact (mul_le_mul_of_nonneg_left (tail_small hW hε hs hd hM ha hw hus)
    (Real.rpow_nonneg hε.le _)).trans (mul_le_mul_of_nonneg_right hr (by norm_num))

end Bound

end Charge

section ClockPriceDef
variable {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : QPT2Cat.T2Class}
  {C : I1BRun.Consts} {dstar : ℝ} {G : QPBXTCCertP.DRGeoP} {sp : ℕ → ℝ}
  {Pl : QPBXTCCert.Plan T F γ L e n c C dstar} {v : Fin c.rows.length} {o : QPBXTCCertP.OwnW}

def ClockPrice (sp : ℕ → ℝ) (Ld : QPGeoFz.Ledg) (Pl : QPBXTCCert.Plan T F γ L e n c C dstar)
    (v : Fin c.rows.length) (o : QPBXTCCertP.OwnW) : Prop :=
  let ε := (F.P γ).ε
  ∀ W us Cφ : ℝ, 0 ≤ W → 0 < Cφ →
    (∃ (a : ℝ) (m : ℕ), 0 ≤ a ∧ W ≤ ε ^ (-a) ∧ 1024 + Cφ ≤ m ∧ m ≤ 200000 ∧
      a + 2 ≤ us - Ld.r / 512 * m / 2) →
    ClockInput sp Pl v o W ε us (QFEgNeed.phiDist (fun k => k.1.1) Cφ)
      (fun k => QPGeoFz.frameFz C dstar (Pl.kind v k) * (1 / 100))

end ClockPriceDef

private theorem locRunHypG_withTst {ρ : QPFRow.FormalRow} {tst : QUO2aRun.Bix → Prop} {z : ρ.κ → ℝ}
    (hz : QRD7.LocRunHypG ρ z) : QRD7.LocRunHypG (QRM12.withTst ρ tst) z :=
  ⟨hz.1, hz.2⟩

private theorem clockPrice_core {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ}
    {e : CD.Key} {n : ℕ} {c : QPT2Cat.T2Class} {C : I1BRun.Consts} {dstar : ℝ}
    {G : QPBXTCCertP.DRGeoP} {sp : ℕ → ℝ} {Ld : QPGeoFz.Ledg}
    {Pl : QPBXTCCert.Plan T F γ L e n c C dstar} {v : Fin c.rows.length} {o : QPBXTCCertP.OwnW}
    (hbox : 2 ≤ C.Cbox) (hDfull : F.D L = QPDFull.Dfull L)
    (hD : G.dist = fun c h k => QPGeoFz.distK c h k / 512)
    (hSafe : ∀ a, G.safe c (c.rows.get v) a → QPGeoFz.safeK F γ 1024 c (c.rows.get v) a)
    (hP : QPBXTCCertP.AdmP G Pl) (ho : QPBXTCCertP.OwnAt G Pl v o)
    (hLd : Ranges Ld C dstar (F.P γ).ε) (hε : (F.P γ).ε ≤ QPConstEx.δT)
    (hraw : ∀ j, j < min ((F.P γ).a (j + 2)) ((F.P γ).ashell (j + 2)))
    (hact : QRM11N.ActInLam L c) (hBS : ∀ b ∈ c.piv, b ∈ c.hist ∧ b.B.Sub b.S)
    (hR : ∀ z, QFInrRegDef.RowRegII (QFGeoHA.rowv T F γ sp L e c v) z
      (QFGeoHA.rowv T F γ sp L e c v).clock)
    (hloc : ∀ z ∈ QPGateL.domRGap T F γ L e c, QRD7.LocRunHypG (QFGeoHA.rowv T F γ sp L e c v) z)
    (hz : ∀ y p cn, ZoneGeometry (QFGeoHA.rowv T F γ sp L e c v) y p cn
      (beforeZone L e) (afterZone L e))
    (hmass : ∀ x y, ∀ k < (QFGeoHA.rowv T F γ sp L e c v).clock,
      Track.LocalMass (afterZone L e k) ((Track.pair (QFGeoHA.rowv T F γ sp L e c v) x y).zA k)
        QPConstEx.CresT (32 * QPConstExCI.DsT)) :
    ClockPrice sp Ld Pl v o := by
  let h := c.rows.get v
  unfold ClockPrice
  intro ε Wc us Cφ hW hC hroom
  obtain ⟨a,m,ha,hw,hm,hm',hus⟩ := hroom
  unfold ClockInput
  intro ρ Pr S A x y hxy E B
  have hx := hloc x hxy.1
  have hy := hloc y hxy.2.1
  have hex : Track.Extra E ρ.clock B A (afterZone L e) := Track.extra hDfull hx hy hR (fun z => hz z _ _)
  have hlater : Track.Later E ρ.clock := Track.row_later (hR x) hraw y
  have hstep : ∀ j, j+1 < ρ.clock → afterZone L e (j+1) ⊆ afterZone L e j := by
    intro j hj
    exact QULd.inner_anti ((Nat.le_add_right _ _).trans
      ((step_depth j).trans ((Nat.le_add_right _ _).trans (pass_depth (j+1)))))
  rw [Track.total_quote]
  refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hclose : Charge.Close L E.W.P c h o k.1.1 (512 * QPGeoFz.floorK C dstar (Pl.kind v k)) := by
    intro p s hp hs hgrade
    exact kind_window (G := G) (Pl := Pl) (v := v) (y := s)
      hbox hD hSafe hP ho hact hBS hp (Finset.mem_filter.1 hs).2 hgrade k hk
  refine Charge.charges_le (k := Pl.kind v k) (z := k.1.1) hLd hε hex hstep hlater (hmass x y)
    hW ha hw hm' hus ?_
  rintro ⟨j',i'⟩ hi
  obtain ⟨hj',hi'⟩ := Finset.mem_sigma.1 hi
  have hj := Finset.mem_range.1 hj'
  obtain ⟨hsurv,hpend,h2⟩ := Track.row_pass (hR x) hx hj y
  exact Charge.seat_reach (R := E.reg j') (t := E.tA j') hC hm (hR x).valid.a_mono.monotone
    (hex.left j' hj).asg hsurv hpend h2 (hmass x y j' hj) hclose hi'

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem allRec_clockPrice (sp : ℕ → ℝ) (ι : QPT2Cat.T2Class → QPT2Cat.KRow → PX.FH.BirthRec → Prop)
    (C : I1BRun.Consts) (hbox : 2 ≤ C.Cbox) (dstar : ℝ)
    (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (cut : QPBXTCStop.CutFam (QXFinal3.F3g Crec P q) γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P q (QXFinal3.T3g Crec P q).fp γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ 0 4000)
    (Ld : QPGeoFz.Ledg) (hLd : Ranges Ld C dstar ((QXFinal3.F3g Crec P q).P γ).ε) :
    QPBXTCCertP.AllRec (QXFinal3.F3g Crec P q) γ cut fun L e n c =>
      let T := QXFinal3.T3g Crec P q
      let F := QXFinal3.F3g Crec P q
      let G := QAWide.geo F γ ι
      ∀ Pl : QPBXTCCert.Plan T F γ L e n c C dstar, QPBXTCCertP.AdmP G Pl → ∀ v o, QPBXTCCertP.OwnAt G Pl v o →
        ClockPrice sp Ld Pl v o := by
  intro L ω j i t hcap pv u hu hne keep T F G Pl hP v o ho
  let c := QPBXTCCert.recC F γ L ω j i pv keep u
  let e := QPT2Cover.key F γ ω L j i
  let h := c.rows.get v
  have hr := List.get_mem c.rows v
  have hct : h.t ≤ j := QRM12ZC.row_clock_le hu pv keep hr
  have hR : ∀ z, QFInrRegDef.RowRegII (QFGeoHA.rowv T F γ sp L e c v) z
      (QFGeoHA.rowv T F γ sp L e c v).clock := fun z =>
    QFInrRegII.regRecII_F3g P q hγ L ω j i t hcap pv keep u sp h z h.t (Nat.le_succ_of_le hct)
  have hloc : ∀ z ∈ QPGateL.domRGap T F γ L e c, QRD7.LocRunHypG (QFGeoHA.rowv T F γ sp L e c v) z := fun z hz =>
    locRunHypG_withTst (QFT2sKeyCGeo.locRunHypG_recC_F3gS P q hγ hs hcap.1 i pv keep u h hct hz
      (QRGC.clsTestsIn_recC_F3g P q hγ hcap.1 i pv keep u hz))
  obtain ⟨_,hz⟩ := allRec_zoneGeometry sp P q hγ cut hl L ω j i t hcap pv u hu hne keep h hr
  have hmass := allRec_chargeMass sp P q hγ cut hl L ω j i t hcap pv u hu hne keep h hr
  have hact := QRM11A.allRec_actInLam F γ cut L ω j i t hcap pv u hu hne keep
  have hBS : ∀ b ∈ c.piv, b ∈ c.hist ∧ b.B.Sub b.S := by
    intro b hb
    have hmem := (QFEgSep.recC_piv_boxOK F γ L ω j i pv keep u hb).1
    exact ⟨hmem,((hR (fun _ => 0)).hA _ hmem).2⟩
  have hε : (F.P γ).ε ≤ QPConstEx.δT :=
    ((QPConstEx.eps_of_inRange (QXFinal.inRange_T hγ)).2.le).trans (QPConstEx.εb_le_δT _)
  exact clockPrice_core (G := G) hbox rfl rfl (fun _ hs => hs.1) hP ho hLd hε
    (Track.raw_later ((F.P γ).ε)) hact hBS hR hloc hz hmass

end QAWide
