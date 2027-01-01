# Atari and MuJoCo

Run the commands from the repository root with Python 3.12. The [appendix](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-control) describes the evaluation settings.

## MuJoCo

[Run all 11 tasks](mujoco_eval.py) on the [256 starts per task](../results/mujoco-episodes.csv). The NumPy setting reproduces the recorded Ant scores on Linux x86-64.

~~~sh
python3 -m pip install envpool==1.4.0 numpy==2.2.6 gymnasium==1.2.3
export NPY_DISABLE_CPU_FEATURES=AVX512F
python3 env/mujoco_eval.py all11
~~~

Click a task to read its policy. To run just that task, use its command in the same shell.

| Policy | Command |
| :--- | :--- |
| [Ant-v5](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/mujoco/gym/heuristic.py#L520) | `python3 env/mujoco_eval.py Ant-v5` |
| [HalfCheetah-v5](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/mujoco/gym/heuristic.py#L683) | `python3 env/mujoco_eval.py HalfCheetah-v5` |
| [Hopper-v5](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/mujoco/gym/heuristic.py#L465) | `python3 env/mujoco_eval.py Hopper-v5` |
| [Humanoid-v5](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/mujoco/gym/heuristic.py#L39) | `python3 env/mujoco_eval.py Humanoid-v5` |
| [HumanoidStandup-v5](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/mujoco/gym/heuristic.py#L332) | `python3 env/mujoco_eval.py HumanoidStandup-v5` |
| [InvertedDoublePendulum-v5](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/mujoco/gym/heuristic.py#L143) | `python3 env/mujoco_eval.py InvertedDoublePendulum-v5` |
| [InvertedPendulum-v5](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/mujoco/gym/heuristic.py#L131) | `python3 env/mujoco_eval.py InvertedPendulum-v5` |
| [Pusher-v5](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/mujoco/gym/heuristic.py#L224) | `python3 env/mujoco_eval.py Pusher-v5` |
| [Reacher-v5](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/mujoco/gym/heuristic.py#L158) | `python3 env/mujoco_eval.py Reacher-v5` |
| [Swimmer-v5](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/mujoco/gym/heuristic.py#L193) | `python3 env/mujoco_eval.py Swimmer-v5` |
| [Walker2d-v5](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/mujoco/gym/heuristic.py#L807) | `python3 env/mujoco_eval.py Walker2d-v5` |

The [five-start HalfCheetah comparison](halfcheetah.py) is a separate experiment against the [original LBG policy](lbg_halfcheetah.py). See the [setup and results](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-mujoco).

## Atari

[Run an Atari policy](atari.py) on one [recorded opening](../results/atari-openings.csv), or omit `--noops` to play all 31.

~~~sh
python3 -m pip install envpool==1.4.0 numpy==2.2.6 gymnasium==1.2.3 ale-py==0.11.2 opencv-python-headless==4.12.0.88
python3 env/atari.py Breakout --noops 0
~~~
