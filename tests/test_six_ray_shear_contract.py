"""Exact producer/consumer witnesses for the marked Navier shear sensor."""
import json
import unittest
from fractions import Fraction
from pathlib import Path


class SixRayShearContract(unittest.TestCase):
    def test_tracefree_pure_shear_replay(self):
        path = Path(__file__).parent / "fixtures" / "strain_six_ray_v1.json"
        contract = json.loads(path.read_text())
        self.assertEqual(contract["ray_order"], ["yz+", "yz-", "xy+", "xy-", "xz+", "xz-"])
        for case in contract["tensors"]:
            with self.subTest(case=case["id"]):
                rays = [tuple(map(Fraction, item)) for item in case["rays"]]
                a = Fraction(case["shear_rate"])
                bias = Fraction(case["common_bias"])
                expected = [
                    (bias, 0), (bias, 0),
                    (bias - a / 5, 2 * a / 5), (bias + a / 5, -2 * a / 5),
                    (bias, 0), (bias, 0),
                ]
                self.assertEqual(rays, expected)
                self.assertEqual(sum(x for x, _ in rays) / 6, bias)
                self.assertEqual(sum(y for _, y in rays), 0)
                # Multiply the signed ray contrast by √5/4=(2φ−1)/4.
                x = rays[2][0] - rays[3][0]
                y = rays[2][1] - rays[3][1]
                estimate = ((-x + 2 * y) / 4, (2 * x + y) / 4)
                self.assertEqual(estimate, (Fraction(case["signed_leakage"]), 0))
                self.assertEqual(estimate, (a / 2, 0))


if __name__ == "__main__":
    unittest.main()
