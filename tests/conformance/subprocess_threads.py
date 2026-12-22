# Programs started from several threads at once: the new process must not wait for a lock of the others.
import subprocess
import threading

done = []


def work():
    for _ in range(25):
        done.append(subprocess.run(["/bin/true"]).returncode)


threads = [threading.Thread(target=work) for _ in range(8)]
for t in threads:
    t.start()
for t in threads:
    t.join()
print(len(done), set(done))
