
namespace ErdosStraus

set_option maxRecDepth 200000 in
/-- The kernel evaluates every one of the 8333 witnesses (no `native_decide`). -/
theorem certs_ok : checkFrom 13 certs = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem certs_length : certs.length = 8333 := by decide +kernel

/-- **Main theorem.** The Erdős–Straus conjecture holds for every `2 ≤ n ≤ 100000`. -/
theorem es_upto (n : Nat) (h2 : 2 ≤ n) (hN : n ≤ 100000) : ES n := by
  by_cases h : n % 12 = 1
  · have := checkFrom_spec certs 13 certs_ok ((n - 13) / 12) (by rw [certs_length]; omega)
    rwa [show 13 + 12 * ((n - 13) / 12) = n by omega] at this
  · exact es_of_not_one_mod_12 n h2 h

end ErdosStraus

#print axioms ErdosStraus.es_upto
#print axioms ErdosStraus.es_of_not_one_mod_12
