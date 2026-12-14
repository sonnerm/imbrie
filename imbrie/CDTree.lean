import imbrie.PRReserve
import imbrie.PRUnionFind

/-! Typed interval trees used in certificate replay. The merge comparison for
a processed child is with the original core mass, including its tag. -/
noncomputable section
namespace ImbrieModel.CD
open ReserveFunction

structure Geometry where
  p : ℝ
  Ag : ℝ
  G : ℝ
  K : ℝ
  κ : ℝ
  Arec : ℝ
  Cs : ℝ
  hp : 1 < p
  hp₂ : p < 2
  hAg : 0 ≤ Ag
  hG : 1 ≤ G
  hK : 1 ≤ K
  hκ : 1 ≤ κ
  hrec : K * Ag + G * (K - 1) ≤ Arec
  hconv : 1 - alpha p ≤ Cs * alpha p
  hlin : cs Arec p + Real.log (K * κ) + 1 / (alpha p * Real.exp 1) ≤ Cs

structure Object where
  lo : ℤ
  hi : ℤ
  ordered : lo ≤ hi
  req : ℕ
  wait : Bool
  deriving DecidableEq

namespace Object

def len (a : Object) : ℕ := (a.hi - a.lo + 1).toNat
def mass (a : Object) : ℕ := max a.len a.req

theorem len_pos (a : Object) : 1 ≤ a.len := by
  have := a.ordered
  unfold len
  omega

theorem mass_pos (a : Object) : 1 ≤ a.mass := a.len_pos.trans (le_max_left ..)

def join (a b : Object) : Object :=
  ⟨min a.lo b.lo, max a.hi b.hi, (min_le_left ..).trans (a.ordered.trans (le_max_left ..)),
    max a.req b.req, true⟩

theorem join_comm (a b : Object) : a.join b = b.join a := by
  simp [join, min_comm, max_comm]

def gap (a b : Object) : ℤ := PR.gapI a.lo a.hi b.lo b.hi

theorem gap_comm (a b : Object) : a.gap b = b.gap a := by
  simp [gap, PR.gapI, max_comm]

/-- A processed representative can only represent its exact former core.
A waiting representative may have expanded in either direction. -/
structure Represents (a b : Object) : Prop where
  lo : a.lo ≤ b.lo
  hi : b.hi ≤ a.hi
  mass : b.mass ≤ a.mass
  frozen : a.wait = false → a = b

theorem Represents.refl (a : Object) : a.Represents a := ⟨le_rfl, le_rfl, le_rfl, fun _ => rfl⟩

theorem Represents.trans {a b c : Object} (h : a.Represents b) (k : b.Represents c) :
    a.Represents c := by
  refine ⟨h.lo.trans k.lo, k.hi.trans h.hi, k.mass.trans h.mass, fun e => ?_⟩
  obtain rfl := h.frozen e
  exact k.frozen e

theorem Represents.waiting {a b : Object} (h : a.Represents b) (e : b.wait = true) :
    a.wait = true := by
  cases t : a.wait
  · have eq := h.frozen t
    rw [eq, e] at t
    contradiction
  · rfl

theorem join_left (a b : Object) : (a.join b).Represents a := by
  refine ⟨min_le_left .., le_max_left .., ?_, by simp [join]⟩
  exact max_le_max (Int.toNat_le_toNat (by
    change a.hi - a.lo + 1 ≤ max a.hi b.hi - min a.lo b.lo + 1
    linarith [min_le_left a.lo b.lo, le_max_left a.hi b.hi])) (le_max_left ..)

theorem join_right (a b : Object) : (a.join b).Represents b := by
  rw [join_comm]
  exact join_left ..

theorem Represents.hull {a b d : Object} (ha : d.Represents a) (hb : d.Represents b)
    (dw : d.wait = true) : d.Represents (a.join b) := by
  refine ⟨le_min ha.lo hb.lo, max_le ha.hi hb.hi, ?_, by simp [dw]⟩
  have hlen : (a.join b).len ≤ d.len := Int.toNat_le_toNat (by
    change max a.hi b.hi - min a.lo b.lo + 1 ≤ d.hi - d.lo + 1
    linarith [le_min ha.lo hb.lo, max_le ha.hi hb.hi])
  exact max_le (hlen.trans (le_max_left ..))
    (max_le ((le_max_right ..).trans ha.mass) ((le_max_right ..).trans hb.mass))

structure Legal (g : Geometry) (a b : Object) : Prop where
  waiting : a.wait = true ∨ b.wait = true
  gap_le : (a.gap b : ℝ) ≤ g.Ag * (min (a.mass : ℝ) b.mass) ^ g.p
  mixed_left : a.wait = false → (a.mass : ℝ) ≤ g.G * b.mass
  mixed_right : b.wait = false → (b.mass : ℝ) ≤ g.G * a.mass

theorem Legal.swap {g : Geometry} {a b : Object} (h : Legal g a b) : Legal g b a := by
  exact ⟨h.waiting.symm, by simpa only [gap_comm b a, min_comm (b.mass : ℝ)] using h.gap_le,
    h.mixed_right, h.mixed_left⟩

theorem Legal.enlarge {g : Geometry} {a b u v : Object} (h : Legal g a b)
    (hu : u.Represents a) (hv : v.Represents b) : Legal g u v := by
  refine ⟨h.waiting.imp hu.waiting hv.waiting, ?_, ?_, ?_⟩
  · apply PR.replayed_gap g.hp g.hAg (by exact_mod_cast a.mass_pos) (by exact_mod_cast b.mass_pos)
      (by exact_mod_cast hu.mass) (by exact_mod_cast hv.mass) _ h.gap_le
    exact_mod_cast PR.gapI_anti hu.lo hu.hi hv.lo hv.hi a.ordered b.ordered
  · intro e
    obtain rfl := hu.frozen e
    exact (h.mixed_left e).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hv.mass)
      (by linarith [g.hG]))
  · intro e
    obtain rfl := hv.frozen e
    exact (h.mixed_right e).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hu.mass)
      (by linarith [g.hG]))

theorem Legal.mass_bound {g : Geometry} {a b : Object} (h : Legal g a b) :
    ((a.join b).mass : ℝ) ≤ a.mass + b.mass + g.Ag * min (a.mass : ℝ) b.mass ^ g.p := by
  have hh := PR.hull_len_le a.ordered b.ordered
  have hg : 0 ≤ a.gap b := le_max_left ..
  have hlen : ((a.join b).len : ℤ) ≤ a.len + b.len + a.gap b := by
    have h1 : ((a.join b).len : ℤ) = max a.hi b.hi - min a.lo b.lo + 1 :=
      Int.toNat_of_nonneg (by linarith [(a.join b).ordered])
    have h2 : (a.len : ℤ) = a.hi - a.lo + 1 := Int.toNat_of_nonneg (by linarith [a.ordered])
    have h3 : (b.len : ℤ) = b.hi - b.lo + 1 := Int.toNat_of_nonneg (by linarith [b.ordered])
    rw [h1, h2, h3]; exact hh
  have bound : (((a.join b).mass : ℕ) : ℤ) ≤ (a.mass : ℤ) + b.mass + a.gap b := by
    have hla : (a.len : ℤ) ≤ a.mass := Int.ofNat_le.mpr (le_max_left ..)
    have hlb : (b.len : ℤ) ≤ b.mass := Int.ofNat_le.mpr (le_max_left ..)
    have hra : (a.req : ℤ) ≤ a.mass := Int.ofNat_le.mpr (le_max_right ..)
    have hrb : (b.req : ℤ) ≤ b.mass := Int.ofNat_le.mpr (le_max_right ..)
    have h0a : (0 : ℤ) ≤ a.mass := Int.natCast_nonneg _
    have h0b : (0 : ℤ) ≤ b.mass := Int.natCast_nonneg _
    rw [mass, Nat.cast_max]
    exact max_le (by linarith) (by
      change ((max a.req b.req : ℕ) : ℤ) ≤ _
      rw [Nat.cast_max]
      exact max_le (by linarith) (by linarith))
  have r : ((a.join b).mass : ℝ) ≤ (a.mass : ℝ) + b.mass + (a.gap b : ℝ) := by
    exact_mod_cast bound
  linarith [h.gap_le]

end Object

structure Tip (ι : Type*) where
  id : ι
  obj : Object
  weight : ℕ
  deriving DecidableEq

inductive Tree (ι : Type*) where
  | tip (t : Tip ι)
  | join (a b : Tree ι)
  | birth (out : Object) (base : Tree ι)
  deriving DecidableEq

namespace Tree
variable {ι : Type*} [DecidableEq ι]

def obj : Tree ι → Object
  | .tip t => t.obj
  | .join a b => a.obj.join b.obj
  | .birth out _ => out

def weight : Tree ι → ℕ
  | .tip t => t.weight
  | .join a b => a.weight + b.weight
  | .birth _ t => t.weight

def ids : Tree ι → Finset ι
  | .tip t => {t.id}
  | .join a b => a.ids ∪ b.ids
  | .birth _ t => t.ids

/-- All local rules are tests on a single vertex or its immediate children. -/
inductive Valid (g : Geometry) : Tree ι → Prop
  | tip (t : Tip ι) (pos : 1 ≤ t.weight)
      (size : if t.obj.wait then (t.obj.mass : ℝ) ≤ g.κ * t.weight
              else t.obj.mass = t.weight) : Valid g (.tip t)
  | join {a b} (left : Valid g a) (right : Valid g b) (disj : Disjoint a.ids b.ids)
      (legal : Object.Legal g a.obj b.obj) : Valid g (.join a b)
  | birth {t out} (base : Valid g t) (waiting : t.obj.wait = true) (processed : out.wait = false)
      (lo : out.lo ≤ t.obj.lo) (hi : t.obj.hi ≤ out.hi) (eligible : t.obj.mass ≤ out.req)
      (growth : (out.mass : ℝ) ≤ g.K * t.obj.mass) : Valid g (.birth out t)

def Reserve (g : Geometry) (t : Tree ι) : Prop :=
  (if t.obj.wait then g.K else 1) * t.obj.mass ≤ F g.p g.Arec g.Cs t.weight

theorem Valid.weight_pos {g : Geometry} {t : Tree ι} (h : t.Valid g) : 1 ≤ t.weight := by
  induction h with
  | tip _ p _ => exact p
  | join _ _ _ _ ih _ => simp only [weight]; omega
  | birth _ _ _ _ _ _ _ ih => exact ih

omit [DecidableEq ι] in
private theorem join_reserve_left {g : Geometry} {a b : Tree ι}
    (legal : Object.Legal g a.obj b.obj) (wa : a.obj.wait = true)
    (ha : 1 ≤ a.weight) (hb : 1 ≤ b.weight) (ra : a.Reserve g) (rb : b.Reserve g) :
    g.K * (a.obj.join b.obj).mass ≤ F g.p g.Arec g.Cs ((a.weight : ℝ) + b.weight) := by
  have hrec : g.K * g.Ag ≤ g.Arec := by
    have h := mul_nonneg (show 0 ≤ g.G by linarith [g.hG]) (sub_nonneg.mpr g.hK)
    linarith [g.hrec]
  have hA : 0 ≤ g.Arec := (mul_nonneg (by linarith [g.hK]) g.hAg).trans hrec
  simp only [Reserve, wa, ite_true] at ra
  cases wb : b.obj.wait with
  | false =>
    simp only [Reserve, wb, Bool.false_eq_true, ite_false, one_mul] at rb
    exact PR.reserve_wp g.hp g.hp₂ hA g.hconv g.hK g.hG g.hrec
      (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast a.obj.mass_pos)
      (by exact_mod_cast b.obj.mass_pos) ra rb (legal.mixed_right wb) legal.mass_bound
  | true =>
    simp only [Reserve, wb, ite_true] at rb
    exact PR.reserve_ww g.hp g.hp₂ hA g.hconv g.hK hrec (by exact_mod_cast ha)
      (by exact_mod_cast hb) (by exact_mod_cast a.obj.mass_pos) (by exact_mod_cast b.obj.mass_pos)
      ra rb legal.mass_bound

theorem Valid.reserve {g : Geometry} {t : Tree ι} (h : t.Valid g) : t.Reserve g := by
  induction h with
  | tip t hw hs =>
    have hA : 0 ≤ g.Arec := by
      have := g.hrec
      have := mul_nonneg (show 0 ≤ g.K by linarith [g.hK]) g.hAg
      have := mul_nonneg (show 0 ≤ g.G by linarith [g.hG]) (sub_nonneg.mpr g.hK)
      linarith
    cases w : t.obj.wait with
    | true =>
      simpa [Reserve, obj, weight, w] using PR.reserve_fresh (p := g.p) g.hp hA g.hK g.hκ g.hlin
        (by exact_mod_cast hw : (1:ℝ) ≤ t.weight) (by simpa [w] using hs)
    | false =>
      have eq : t.obj.mass = t.weight := by simpa [w] using hs
      have hkk : 1 ≤ g.K * g.κ := one_le_mul_of_one_le_of_one_le g.hK g.hκ
      have hr := linear_le_F g.hp hA hkk g.hlin (show (1:ℝ) ≤ t.weight by exact_mod_cast hw)
      simp only [Reserve, obj, weight, w, Bool.false_eq_true, ite_false, one_mul, eq]
      exact le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hkk) hr
  | @join a b va vb _ legal ra rb =>
    rcases legal.waiting with wa | wb
    · simpa [Reserve, obj, Object.join, weight] using join_reserve_left legal wa va.weight_pos vb.weight_pos ra rb
    · have bound := join_reserve_left legal.swap wb vb.weight_pos va.weight_pos rb ra
      rw [Object.join_comm, add_comm (b.weight : ℝ)] at bound
      simpa [Reserve, obj, Object.join, weight] using bound
  | birth base w proc _ _ _ growth ih =>
    simpa [Reserve, obj, weight, proc] using growth.trans (by simpa [Reserve, w] using ih)

end Tree
end ImbrieModel.CD
